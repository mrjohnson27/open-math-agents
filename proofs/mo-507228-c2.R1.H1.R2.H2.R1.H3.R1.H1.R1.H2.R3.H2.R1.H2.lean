import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

-- Two-pair seed for lengths 17–18. The definitions mix, good, Allowed and
-- the two lemmas splitBit and valid are from Scott Patterson with OpenAI
-- Codex, SunPatch, 15–16 checkpoint 016. Other code is independent.
namespace SunTiny

def mix : List ℕ → ℕ → ℕ
 | [], _ => 0
 | x::xs, m => (m <<< x) ||| mix xs m

def good (G A : ℕ) (xs : List ℕ) : Bool :=
  xs.all fun x => (0 < x) && x < A && G % x == 0 && G % (A-x) == 0

def Allowed (G x : ℕ) := 0 < x ∧ x ∣ G

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem splitBit {xs : List ℕ} {m z : ℕ} (h : (mix xs m).testBit z = true) :
    ∃ x ∈ xs, ∃ y : ℕ, x+y = z ∧ m.testBit y = true := by
  induction xs with
  | nil => simp [mix] at h
  | cons x xs ih =>
    simp only [mix,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨l,h⟩|h
    · exact ⟨x,by simp,z-x,by omega,h⟩
    · obtain ⟨y,hy,z,e,k⟩ := ih h
      exact ⟨y,by simp [hy],z,e,k⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem valid {G A : ℕ} {xs : List ℕ} (h : good G A xs = true)
    {x : ℕ} (hx : x ∈ xs) : ∃ w, Allowed G w ∧ Allowed G x ∧ w+x=A := by
  have u := List.all_eq_true.mp h _ hx
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at u
  exact ⟨A-x,⟨by omega,Nat.dvd_of_mod_eq_zero u.2⟩,
    ⟨u.1.1.1,Nat.dvd_of_mod_eq_zero u.1.2⟩,by omega⟩

structure Row where
  a : ℕ
  m : ℕ
  xs : List ℕ

def chk (r : Row) : Bool :=
  good 3326400 r.a r.xs && mix r.xs 1 == r.m

def need (a b : ℕ) : ℕ :=
  let l := (a+b-16)/2
  (2^((a+b+17)/2+1-l)-1) <<< l

def pair (r s : Row) : Bool :=
  (mix r.xs s.m &&& need r.a s.a) == need r.a s.a

def ok (rs : List Row) : Bool :=
  (rs.all chk && (List.range 63).all (fun k => rs.any fun r => r.a == k+10)) &&
  rs.all (fun r => rs.all (pair r))

theorem andTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem pick {rs : List Row} (h : ok rs = true) {a : ℕ} (ha : 10 ≤ a) (ha' : a ≤ 72) :
    ∃ r ∈ rs, r.a = a := by
  obtain ⟨r,hr,hr'⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (andTrue (andTrue h).1).2 (a-10)
       (List.mem_range.mpr (by omega)))
  exact ⟨r,hr,(eq_of_beq hr').trans (by omega)⟩

theorem realize {rs : List Row} (h : ok rs = true) {a b z : ℕ}
    (ha : 10 ≤ a) (ha' : a ≤ 72) (hb : 10 ≤ b) (hb' : b ≤ 72)
    (hl : a+b ≤ 2*z+17) (hu : 2*z ≤ a+b+17) :
    ∃ w x y t, Allowed 3326400 w ∧ Allowed 3326400 x ∧
      Allowed 3326400 y ∧ Allowed 3326400 t ∧ w+x=a ∧ y+t=b ∧ x+t=z := by
  obtain ⟨r,hr,rfl⟩ := pick h ha ha'
  obtain ⟨s,hs,rfl⟩ := pick h hb hb'
  have check := List.all_eq_true.mp (andTrue (andTrue h).1).1
  have hpair := List.all_eq_true.mp (List.all_eq_true.mp (andTrue h).2 _ hr) _ hs
  have bits : (need r.a s.a).testBit z = true := by
    unfold need
    dsimp only
    rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  unfold pair at hpair
  have e := congrArg (fun n : ℕ => n.testBit z) (eq_of_beq hpair)
  rw [Nat.testBit_and,bits,Bool.and_true] at e
  obtain ⟨x,hx,t,hxt,ht⟩ := splitBit e
  rw [← eq_of_beq (andTrue (check _ hs)).2] at ht
  obtain ⟨t',ht',u,htu,hu⟩ := splitBit ht
  have h1 : ((2:ℕ)^0).testBit u = true := by simpa using hu
  rw [Nat.testBit_two_pow] at h1
  have h0 : u = 0 := by simpa [eq_comm] using h1
  obtain ⟨w,hw,hx',hwx⟩ := valid (andTrue (check _ hr)).1 hx
  obtain ⟨y,hy,ht'',hyt⟩ := valid (andTrue (check _ hs)).1 ht'
  exact ⟨w,x,y,t',hw,hx',hy,ht'',hwx,hyt,by omega⟩

def rows : List Row := [
  ⟨10,1022,[1,2,3,4,5,6,7,8,9]⟩,
  ⟨11,2046,[1,2,3,4,5,6,7,8,9,10]⟩,
  ⟨12,4094,[1,2,3,4,5,6,7,8,9,10,11]⟩,
  ⟨13,8190,[1,2,3,4,5,6,7,8,9,10,11,12]⟩,
  ⟨14,8188,[2,3,4,5,6,7,8,9,10,11,12]⟩,
  ⟨15,24570,[1,3,4,5,6,7,8,9,10,11,12,14]⟩,
  ⟨16,57334,[1,2,4,5,6,7,8,9,10,11,12,14,15]⟩,
  ⟨17,122862,[1,2,3,5,6,7,8,9,10,11,12,14,15,16]⟩,
  ⟨18,122844,[2,3,4,6,7,8,9,10,11,12,14,15,16]⟩,
  ⟨19,384954,[1,3,4,5,7,8,9,10,11,12,14,15,16,18]⟩,
  ⟨20,384884,[2,4,5,6,8,9,10,11,12,14,15,16,18]⟩,
  ⟨21,1433322,[1,3,5,6,7,9,10,11,12,14,15,16,18,20]⟩,
  ⟨22,3530198,[1,2,4,6,7,8,10,11,12,14,15,16,18,20,21]⟩,
  ⟨23,7723950,[1,2,3,5,7,8,9,11,12,14,15,16,18,20,21,22]⟩,
  ⟨24,7722844,[2,3,4,6,8,9,10,12,14,15,16,18,20,21,22]⟩,
  ⟨25,24497850,[1,3,4,5,7,9,10,11,14,15,16,18,20,21,22,24]⟩,
  ⟨26,58056054,[1,2,4,5,6,8,10,11,12,14,15,16,18,20,21,22,24,25]⟩,
  ⟨27,58039020,[2,3,5,6,7,9,11,12,15,16,18,20,21,22,24,25]⟩,
  ⟨28,192239066,[1,3,4,6,7,8,10,12,14,16,18,20,21,22,24,25,27]⟩,
  ⟨29,460639158,[1,2,4,5,7,8,9,11,14,15,18,20,21,22,24,25,27,28]⟩,
  ⟨30,460707692,[2,3,5,6,8,9,10,12,14,15,16,18,20,21,22,24,25,27,28]⟩,
  ⟨31,1534168794,[1,3,4,6,7,9,10,11,15,16,20,21,22,24,25,27,28,30]⟩,
  ⟨32,1534418356,[2,4,5,7,8,10,11,12,14,16,18,20,21,22,24,25,27,28,30]⟩,
  ⟨33,5828287338,[1,3,5,6,8,9,11,12,15,18,21,22,24,25,27,28,30,32]⟩,
  ⟨34,14417221334,[1,2,4,6,7,9,10,12,14,16,18,20,22,24,25,27,28,30,32,33]⟩,
  ⟨35,14414826924,[2,3,5,7,8,10,11,14,15,20,21,24,25,27,28,30,32,33]⟩,
  ⟨36,48779090778,[1,3,4,6,8,9,11,12,14,15,16,18,20,21,22,24,25,27,28,30,32,33,35]⟩,
  ⟨37,117480462006,[1,2,4,5,7,9,10,12,15,16,21,22,25,27,28,30,32,33,35,36]⟩,
  ⟨38,117462879596,[2,3,5,6,8,10,11,14,16,18,20,22,24,27,28,30,32,33,35,36]⟩,
  ⟨39,117493258968,[3,4,6,7,9,11,12,14,15,18,21,24,25,27,28,30,32,33,35,36]⟩,
  ⟨40,117362234800,[4,5,7,8,10,12,15,16,18,20,22,24,25,28,30,32,33,35,36]⟩,
  ⟨41,1216720489314,[1,5,6,8,9,11,14,16,20,21,25,27,30,32,33,35,36,40]⟩,
  ⟨42,1216976574148,[2,6,7,9,10,12,14,15,18,20,21,22,24,27,28,30,32,33,35,36,40]⟩,
  ⟨43,5613965118858,[1,3,7,8,10,11,15,16,18,21,22,25,27,28,32,33,35,36,40,42]⟩,
  ⟨44,5614886542100,[2,4,8,9,11,12,14,16,20,22,24,28,30,32,33,35,36,40,42]⟩,
  ⟨45,23202675070506,[1,3,5,9,10,12,15,18,20,21,24,25,27,30,33,35,36,40,42,44]⟩,
  ⟨46,58382889602134,[1,2,4,6,10,11,14,16,18,21,22,24,25,28,30,32,35,36,40,42,44,45]⟩,
  ⟨47,58390253459628,[2,3,5,7,11,12,14,15,20,22,25,27,32,33,35,36,40,42,44,45]⟩,
  ⟨48,58357217333592,[3,4,6,8,12,15,16,18,20,21,24,27,28,30,32,33,36,40,42,44,45]⟩,
  ⟨49,339792502014642,[1,4,5,7,9,14,16,21,22,24,25,27,28,33,35,40,42,44,45,48]⟩,
  ⟨50,339857848452452,[2,5,6,8,10,14,15,18,20,22,25,28,30,32,35,36,40,42,44,45,48]⟩,
  ⟨51,1465761896172234,[1,3,6,7,9,11,15,16,18,21,24,27,30,33,35,36,40,42,44,45,48,50]⟩,
  ⟨52,1465723546310036,[2,4,7,8,10,12,16,20,22,24,25,27,28,30,32,36,40,42,44,45,48,50]⟩,
  ⟨53,1464597038238504,[3,5,8,9,11,18,20,21,25,28,32,33,35,42,44,45,48,50]⟩,
  ⟨54,1465731835516496,[4,6,9,10,12,14,18,21,22,24,27,30,32,33,36,40,42,44,45,48,50]⟩,
  ⟨55,19475693927697570,[1,5,7,10,11,15,20,22,25,27,28,30,33,35,40,44,45,48,50,54]⟩,
  ⟨56,55508952190900550,[1,2,6,8,11,12,14,16,20,21,24,28,32,35,36,40,42,44,45,48,50,54,55]⟩,
  ⟨57,127547864097264270,[1,2,3,7,9,12,15,21,22,24,25,27,30,32,33,35,36,42,45,48,50,54,55,56]⟩,
  ⟨58,127531332883793180,[2,3,4,8,10,14,16,18,22,25,28,30,33,36,40,42,44,48,50,54,55,56]⟩,
  ⟨59,127560979813812792,[3,4,5,9,11,14,15,24,27,32,35,44,45,48,50,54,55,56]⟩,
  ⟨60,127566556058457200,[4,5,6,10,12,15,16,18,20,24,25,27,28,30,32,33,35,36,40,42,44,45,48,50,54,55,56]⟩,
  ⟨61,1280184555577346274,[1,5,6,7,11,16,21,25,28,33,36,40,45,50,54,55,56,60]⟩,
  ⟨62,1280452798669148612,[2,6,7,8,12,14,18,20,22,27,30,32,35,40,42,44,48,50,54,55,56,60]⟩,
  ⟨63,1279343464716469128,[3,7,8,9,15,18,21,27,28,30,33,35,36,42,45,48,54,55,56,60]⟩,
  ⟨64,10503824868960716562,[1,4,8,9,10,14,16,20,22,24,28,32,36,40,42,44,48,50,54,55,56,60,63]⟩,
  ⟨65,28950318229069270566,[1,2,5,9,10,11,15,20,21,25,30,32,33,35,40,44,45,50,54,55,56,60,63,64]⟩,
  ⟨66,28950603032632302668,[2,3,6,10,11,12,16,18,21,22,24,30,33,36,42,44,45,48,50,54,55,56,60,63,64]⟩,
  ⟨67,102718141021823178906,[1,3,4,7,11,12,22,25,27,32,35,40,42,45,55,56,60,63,64,66]⟩,
  ⟨68,102701512085388677428,[2,4,5,8,12,14,18,20,24,28,32,33,35,36,40,44,48,50,54,56,60,63,64,66]⟩,
  ⟨69,102664395832615289448,[3,5,6,9,14,15,21,24,25,27,33,36,42,44,45,48,54,55,60,63,64,66]⟩,
  ⟨70,102737562792130364624,[4,6,7,10,14,15,16,20,22,25,28,30,35,40,42,45,48,50,54,55,56,60,63,64,66]⟩,
  ⟨71,1283310864613786093986,[1,5,7,8,11,15,16,21,27,35,36,44,50,55,56,60,63,64,66,70]⟩,
  ⟨72,1283293172343480062788,[2,6,8,9,12,16,18,22,24,27,28,30,32,36,40,42,44,45,48,50,54,56,60,63,64,66,70]⟩]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem ok_rows : ok rows = true := by decide +kernel

theorem seed {G : ℕ} (hG : 3326400 ∣ G) {a b z : ℕ}
    (ha : 10 ≤ a) (ha' : a ≤ 72) (hb : 10 ≤ b) (hb' : b ≤ 72)
    (hl : a+b ≤ 2*z+17) (hu : 2*z ≤ a+b+17) :
    ∃ w x y t, Allowed G w ∧ Allowed G x ∧ Allowed G y ∧ Allowed G t ∧
      w+x=a ∧ y+t=b ∧ x+t=z := by
  obtain ⟨w,x,y,t,hw,hx,hy,ht,eq⟩ := realize ok_rows ha ha' hb hb' hl hu
  have f : ∀ v, Allowed 3326400 v → Allowed G v :=
    fun _ h => ⟨h.1,dvd_trans h.2 hG⟩
  exact ⟨w,x,y,t,f _ hw,f _ hx,f _ hy,f _ ht,eq⟩
end SunTiny

-- Generic coprime strides. Uses an explicit Bézout pair u,v.
namespace SunTiny

theorem centered {Z H : ℤ} (hp : 0 < H) :
    ∃ k : ℤ, -(H) ≤ Z-2*H*k ∧ Z-2*H*k ≤ H := by
  refine ⟨(Z+H)/(2*H), ?_⟩
  have a := Int.emod_add_mul_ediv (Z+H) (2*H)
  have b := Int.emod_nonneg (Z+H) (show 2*H ≠ 0 by omega)
  have c := Int.emod_lt_of_pos (Z+H) (show 0 < 2*H by omega)
  omega

theorem narrow {D c b N : ℤ} (hd : 0 < D)
    (lo : (19+c)*D ≤ N) (hi : N ≤ (145-c)*D)
    (lf : -(D*c) ≤ N-2*D*b) (uf : N-2*D*b ≤ D*c) :
    10 ≤ b ∧ b ≤ 72 := by
  have lb : 19 ≤ 2*b :=
    Int.le_of_mul_le_mul_left (a:=D) (by linarith only [lo,uf]) hd
  have ub : 2*b ≤ 145 :=
    Int.le_of_mul_le_mul_left (a:=D) (by linarith only [hi,lf]) hd
  omega

set_option maxHeartbeats 3000000 in
theorem strideSplit {D c R Z u v : ℤ} (hd : 0 < D) (hmax : D ≤ 17)
    (hc : 0 < c) (huv : D*u+c*v=1)
    (hx : (19+c)*D ≤ (2*D+c)*R-2*Z)
    (hX : (2*D+c)*R-2*Z ≤ (145-c)*D)
    (hy : (19+c)*D ≤ 2*Z-c*R)
    (hY : 2*Z-c*R ≤ (145-c)*D) :
    ∃ a b z : ℤ, 10 ≤ a ∧ a ≤ 72 ∧ 10 ≤ b ∧ b ≤ 72 ∧
      a+b ≤ 2*z+17 ∧ 2*z ≤ a+b+17 ∧ a+b=R ∧ D*b+c*z=Z := by
  obtain ⟨k,lk,uk⟩ := centered (Z:=2*Z-c*R-2*D*(u*Z)) (Int.mul_pos hd hc)
  let b := u*Z+c*k
  let z := v*Z-D*k
  have eq : D*b+c*z=Z := by
    dsimp only [b,z]
    calc
      _ = (D*u+c*v)*Z := by ring
      _ = Z := by rw [huv,one_mul]
  have l : -(D*c) ≤ 2*Z-c*R-2*D*b := by
    dsimp only [b]
    linarith only [lk]
  have h : 2*Z-c*R-2*D*b ≤ D*c := by
    dsimp only [b]
    linarith only [uk]
  have ha := narrow (b:=R-b) hd hx hX (by linarith only [h]) (by linarith only [l])
  have hb := narrow hd hy hY l h
  have lz : -D ≤ 2*z-R :=
    Int.le_of_mul_le_mul_left (a:=c) (by linarith only [l,eq]) hc
  have hz : 2*z-R ≤ D :=
    Int.le_of_mul_le_mul_left (a:=c) (by linarith only [h,eq]) hc
  exact ⟨R-b,b,z,ha.1,ha.2,hb.1,hb.2,by omega,by omega,by omega,eq⟩

set_option maxHeartbeats 3000000 in
theorem strideBox {G : ℕ} (hG : 3326400 ∣ G)
    {i j c R B u v : ℤ} (hd : i < j) (hmax : j-i ≤ 17)
    (hc : 0 < c) (huv : (j-i)*u+c*v=1)
    (hx : (19+c)*(j-i) ≤ (2*j+c)*R-2*B)
    (hX : (2*j+c)*R-2*B ≤ (145-c)*(j-i))
    (hy : (19+c)*(j-i) ≤ 2*B-(2*i+c)*R)
    (hY : 2*B-(2*i+c)*R ≤ (145-c)*(j-i)) :
    ∃ w x y t : ℕ, Allowed G w ∧ Allowed G x ∧ Allowed G y ∧ Allowed G t ∧
      (w:ℤ)+x+y+t=R ∧ i*w+(i+c)*x+j*y+(j+c)*t=B := by
  obtain ⟨a,b,z,la,ua,lb,ub,lz,uz,e,f⟩ :=
    strideSplit (R:=R) (Z:=B-i*R) (by omega) hmax hc huv
      (by linarith only [hx]) (by linarith only [hX]) (by linarith only [hy]) (by linarith only [hY])
  obtain ⟨w,x,y,t,hw,hx',hy',ht,ew,ey,ex⟩ :=
    seed (a:=a.toNat) (b:=b.toNat) (z:=z.toNat) hG (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have er : (w:ℤ)+x+y+t=R := by omega
  have eb : (y:ℤ)+t=b := by omega
  have ez : (x:ℤ)+t=z := by omega
  refine ⟨w,x,y,t,hw,hx',hy',ht,er,?_⟩
  calc
    _ = i*((w:ℤ)+x+y+t)+(j-i)*((y:ℤ)+t)+c*((x:ℤ)+t) := by ring
    _ = B := by rw [er,eb,ez]; linarith only [f]
end SunTiny

-- Scott Patterson (@scottypotty62-sketch) with OpenAI Codex.
-- Adapted from CP016 SunRectangle for a new SunTiny seed with stride 1 or 2.
-- New schedule decoding supports arbitrary changes of orientation, five-bit
-- sites, and numeric reflection representatives. The endpoint/gap table
-- now has two 40-bit fields per level.
-- From a seed rectangle on four sites, add the remaining positions
-- one at a time. The two coordinates are masses in a moving basis.
-- The first coordinate absorbs a divisor gap and the second pays only
-- its projection. Reflection swaps the two roles. Each schedule thus
-- covers a whole band, with neither a period nor individual residues.
--
-- Arithmetic checks use kernel reduction. In the divisor table each
-- successive 40-bit field is the endpoint or the gap. In the schedule
-- each move consists of a site index and a divisor-table index.

open Finset
namespace SunGrid

inductive Idx : ℕ → ℕ → ℕ → Prop where
| nil : Idx 0 0 0
| skip {n c m} : Idx n c m → Idx (n+1) c m
| take {n c m} : Idx n c m → Idx (n+1) (c+1) (2^n ||| m)

def Made (k G m : ℕ) (R B : ℤ) : Prop :=
  ∃ f : Fin k → ℕ, (∀ i, m.testBit i.val = true → 0 < f i ∧ f i ∣ G) ∧
    (∀ i, m.testBit i.val = false → f i = 0) ∧
    ((∑ i, f i : ℕ) : ℤ) = R ∧ ((∑ i, i.val * f i : ℕ) : ℤ) = B

theorem encode (n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n) :
    ∃ m, Idx n s.card m ∧ ∀ i : ℕ, m.testBit i = true ↔ i ∈ s := by
  induction n generalizing s with
  | zero =>
    have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by have := hs i hi; omega)
    subst s
    exact ⟨0, Idx.nil, by simp⟩
  | succ n ih =>
    by_cases h : n ∈ s
    · obtain ⟨m,hm,em⟩ := ih (s.erase n) (by
        intro i hi
        obtain ⟨hne,mem⟩ := mem_erase.mp hi
        have := hs i mem
        omega)
      have e : (s.erase n).card + 1 = s.card := card_erase_add_one h
      refine ⟨2^n ||| m,e ▸ Idx.take hm,?_⟩
      intro i
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, em,mem_erase]
      by_cases hin : i = n
      · subst i
        simp [h]
      · simp [hin,Ne.symm hin]
    · obtain ⟨m,hm,em⟩ := ih s (by
        intro i hi
        have hne : i ≠ n := by rintro rfl; exact h hi
        have := hs i hi
        omega)
      exact ⟨m,Idx.skip hm,em⟩

theorem mask {k : ℕ} (s : Finset (Fin k)) :
    ∃ m, Idx k s.card m ∧ ∀ i : Fin k, m.testBit i.val = true ↔ i ∈ s := by
  obtain ⟨m,hm,em⟩ := encode k (s.image Fin.val) (by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact i.isLt)
  rw [card_image_of_injective s Fin.val_injective] at hm
  exact ⟨m,hm,fun i => by rw [em, mem_image]; simp only [Fin.val_inj, exists_eq_right]⟩

end SunGrid

namespace SunGrid

/-- The mass and first moment are integers. Basis directions are doubled positions,
so an initial pair may be centered at a half-integer. -/
def Box (A : ℤ → ℤ → Prop) (p q l h a b : ℤ) : Prop :=
  ∀ R B : ℤ, (q-p)*l ≤ q*R-2*B → q*R-2*B ≤ (q-p)*h →
    (q-p)*a ≤ 2*B-p*R → 2*B-p*R ≤ (q-p)*b → A R B

/-- Every integer from 1 through t lies less than d above some legal coefficient. -/
def Net (F : ℕ) (t d : ℤ) : Prop :=
  ∀ X : ℤ, 1 ≤ X → X ≤ t →
    ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ (c : ℤ) ≤ X ∧ X < c+d

theorem takeCoeff {F : ℕ} {t d W u X : ℤ}
    (net : Net F t d) (td : 0 < t) (last : ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ (c : ℤ) = t)
    (hw : 0 < W) (lo : W*(1+u) ≤ X) (hi : X ≤ W*(t+u+d)) :
    ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ W*u ≤ X-W*c ∧ X-W*c ≤ W*(u+d) := by
  by_cases big : W*(t+u) ≤ X
  · obtain ⟨c,hc,dc,rfl⟩ := last
    exact ⟨c,hc,dc,by linarith, by linarith⟩
  let z := X - W*u
  have h1 : 1 ≤ z / W := (Int.le_ediv_iff_mul_le hw).mpr (by dsimp [z]; linarith)
  have h2 : z / W < t := (Int.ediv_lt_iff_lt_mul hw).mpr (by dsimp [z]; linarith)
  obtain ⟨c,hc,dc,x,y⟩ := net _ h1 h2.le
  have xc := (Int.le_ediv_iff_mul_le hw).mp x
  have yc := (Int.ediv_lt_iff_lt_mul hw).mp y
  dsimp [z] at xc yc
  exact ⟨c,hc,dc,by linarith, by linarith⟩

theorem squeeze {W l h X e a b : ℤ}
    (lo : W*l ≤ X) (hi : X ≤ W*h) (hw : 0 < W)
    (l₀ : a ≤ e*l) (l₁ : a ≤ e*h) (h₀ : e*l ≤ b) (h₁ : e*h ≤ b) :
    W*a ≤ e*X ∧ e*X ≤ W*b := by
  rcases Int.le_total 0 e with he | he
  · constructor
    · linarith only [Int.mul_le_mul_of_nonneg_left l₀ hw.le,
        Int.mul_le_mul_of_nonneg_left lo he]
    · linarith only [Int.mul_le_mul_of_nonneg_left h₁ hw.le,
        Int.mul_le_mul_of_nonneg_left hi he]
  · constructor
    · linarith only [Int.mul_le_mul_of_nonneg_left l₁ hw.le,
        Int.mul_le_mul_of_nonpos_left he hi]
    · linarith only [Int.mul_le_mul_of_nonneg_left h₀ hw.le,
        Int.mul_le_mul_of_nonpos_left he lo]

def Add (A : ℤ → ℤ → Prop) (j : ℤ) (F : ℕ) : ℤ → ℤ → Prop :=
  fun R B => ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ A (R-c) (B-j*c)

/-- Replace the left direction p by twice the new site j. -/
theorem extend {A : ℤ → ℤ → Prop} {p q l h a b j u v w d t : ℤ} {F : ℕ}
    (old : Box A p q l h a b)
    (net : Net F t d) (td : 0 < t) (last : ∃ c : ℕ, 0 < c ∧ c ∣ F ∧ (c : ℤ) = t)
    (pq : p < q) (jq : 2*j < q)
    (left : (q-p)*l ≤ (q-2*j)*u)
    (right : (q-2*j)*(u+d) ≤ (q-p)*h)
    (a₀ : (q-p)*(a-v) ≤ (2*j-p)*u)
    (a₁ : (q-p)*(a-v) ≤ (2*j-p)*(u+d))
    (b₀ : (2*j-p)*u ≤ (q-p)*(b-w))
    (b₁ : (2*j-p)*(u+d) ≤ (q-p)*(b-w)) :
    Box (Add A j F) (2*j) q (1+u) (t+u+d) v w := by
  intro R B x₀ x₁ y₀ y₁
  have hw : 0 < q-2*j := by omega
  have hp : 0 ≤ q-p := by omega
  obtain ⟨c,hc,dc,lo,hi⟩ := takeCoeff net td last hw x₀ x₁
  obtain ⟨s₀,s₁⟩ := squeeze lo hi hw a₀ a₁ b₀ b₁
  refine ⟨c,hc,dc,old _ _ ?_ ?_ ?_ ?_⟩
  · linarith only [left,lo]
  · linarith only [right,hi]
  · apply Int.le_of_mul_le_mul_left _ hw
    linarith only [s₀,Int.mul_le_mul_of_nonneg_left y₀ hp]
  · apply Int.le_of_mul_le_mul_left _ hw
    linarith only [s₁,Int.mul_le_mul_of_nonneg_left y₁ hp]

theorem reverse {A : ℤ → ℤ → Prop} {p q l h a b : ℤ} (old : Box A p q l h a b) :
    Box (fun R B => A R (-B)) (-q) (-p) a b l h := by
  intro R B x₀ x₁ y₀ y₁
  exact old _ _ (by linarith) (by linarith) (by linarith) (by linarith)

theorem none {k G : ℕ} : Made k G 0 0 0 := by
  refine ⟨fun _ => 0, ?_, ?_, ?_, ?_⟩ <;> simp

theorem put {k G m j : ℕ} {R B : ℤ}
    (hj : j < k) (free : m.testBit j = false)
    (add : Add (Made k G m) j G R B) : Made k G (2^j ||| m) R B := by
  obtain ⟨c,hc,dc,f,hf,hz,e,t⟩ := add
  let y : Fin k := ⟨j,hj⟩
  have fy : f y = 0 := hz _ free
  refine ⟨fun i => f i + if i = y then c else 0, ?_, ?_, ?_, ?_⟩
  · intro i h
    by_cases he : i = y
    · subst i
      simp [fy,hc,dc]
    · have ne : j ≠ i.val := fun hx => he (Fin.ext hx.symm)
      simp [Nat.testBit_or,ne] at h
      simpa [he] using hf i h
  · intro i h
    simp [Nat.testBit_or,Nat.testBit_two_pow] at h
    have ne : i ≠ y := fun he => h.1 (congrArg Fin.val he.symm)
    simp [ne,hz _ h.2]
  · rw [sum_add_distrib,sum_ite_eq',if_pos (mem_univ y),Int.natCast_add,e]
    omega
  · simp only [Nat.mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',
      if_pos (mem_univ y),Int.natCast_add,Int.natCast_mul,t]
    change B-j*c+j*c=B
    ring

theorem mono {A C : ℤ → ℤ → Prop} {p q l h a b : ℤ}
    (w : Box A p q l h a b) (u : ∀ R B, A R B → C R B) :
    Box C p q l h a b :=
  fun R B h₁ h₂ h₃ h₄ => u R B (w R B h₁ h₂ h₃ h₄)


def startMask (s t c : ℕ) :=
  2^(t+c) ||| (2^t ||| (2^(s+c) ||| (2^s ||| 0)))

theorem initial {k G s t c : ℕ} {L H u v : ℤ}
    (hs : s+c < t) (ht : t+c < k) (hc : 0 < c)
    (hm : t ≤ s+17) (huv : ((t:ℤ)-s)*u+c*v=1)
    (hl : 19+(c:ℤ) ≤ 2*L) (hh : 2*H ≤ 145-(c:ℤ))
    (p : 3326400 ∣ G) :
    Box (Made k G (startMask s t c)) (2*s+c) (2*t+c) L H L H := by
  intro R B x X y Y
  have hd : 0 ≤ (t:ℤ)-s := by omega
  have left := Int.mul_le_mul_of_nonneg_right hl hd
  have right := Int.mul_le_mul_of_nonneg_right hh hd
  obtain ⟨a,b,d,f,ha,hb,hd',hf,e,g⟩ :=
    SunTiny.strideBox (B:=B) (R:=R) p (by omega) (by omega) (by omega) huv
      (by linarith only [left,x]) (by linarith only [right,X])
      (by linarith only [left,y]) (by linarith only [right,Y])
  refine put ht ?_ ⟨f,hf.1,hf.2,?_⟩
  · simp [Nat.testBit_or, Nat.testBit_two_pow]; omega
  refine put (j := t) (by omega) ?_ ⟨d,hd'.1,hd'.2,?_⟩
  · simp [Nat.testBit_or, Nat.testBit_two_pow]; omega
  refine put (j := s+c) (by omega) ?_ ⟨b,hb.1,hb.2,?_⟩
  · simp [Nat.testBit_two_pow]; omega
  refine put (j := s) (by omega) (by simp) ⟨a,ha.1,ha.2,?_⟩
  simp only [Int.natCast_add]
  rw [show R-f-d-b-a=0 by omega,
    show B-((t:ℤ)+c)*f-t*d-((s:ℤ)+c)*b-s*a=0 by linarith only [g]]
  exact none

end SunGrid

namespace SunGrid

def radix : ℕ := 1099511627776
def Code (T i : ℕ) : ℕ := T >>> (80*i)
def top (T i : ℕ) : ℕ := Code T i % radix
def gap (T i : ℕ) : ℕ := Code T i / radix % radix

-- Reuse all preceding endpoints when the gap increases. Each net only
-- needs a fresh chain from the new endpoint to the previous endpoint.
def chain (G d stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, v, _ => v == stop
  | n+1, v, z =>
    let w := z % radix
    decide (0 < v) && (G % v == 0) && decide (v ≤ w+d) &&
      chain G d stop n w (z / radix)

def Good (G t d : ℕ) := 0 < t ∧ t ∣ G ∧ Net G t d

theorem chain_sound {G d stop n v z : ℕ} (base : Good G stop d)
    (ok : chain G d stop n v z = true) : Good G v d := by
  induction n generalizing v z with
  | zero =>
    simp only [chain,beq_iff_eq] at ok
    rw [ok]
    exact base
  | succ n ih =>
    simp only [chain,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
    obtain ⟨⟨⟨a,b⟩,c⟩,r⟩ := ok
    obtain ⟨x,y,w⟩ := ih r
    refine ⟨a,Nat.dvd_of_mod_eq_zero b,?_⟩
    intro X lo hi
    by_cases h : X ≤ (↑(z % radix) : ℤ)
    · exact w X lo h
    by_cases h' : X = (v:ℤ)
    · obtain ⟨_,_,_,_,e⟩ := w _ (by omega) le_rfl
      obtain ⟨i,_,_,p,q⟩ := w _ (by omega) le_rfl
      exact ⟨v,a,Nat.dvd_of_mod_eq_zero b,by omega,by omega⟩
    exact ⟨z%radix,x,y,by omega,by omega⟩

def Nets (G T n : ℕ) : Prop := ∀ i : ℕ, i < n → Good G (top T i) (gap T i)

def prevTop (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => top T i

def prevGap (T : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => gap T i

theorem previous_net {G T n d : ℕ} (old : Nets G T n) (le : prevGap T n ≤ d) :
    Good G (prevTop T n) d := by
  cases n with
  | zero =>
    change 1 ≤ d at le
    change Good G 1 d
    refine ⟨by decide,one_dvd _,?_⟩
    intro X lo hi
    exact ⟨1,by decide,one_dvd _,by omega,by omega⟩
  | succ i =>
    change gap T i ≤ d at le
    change Good G (top T i) d
    obtain ⟨p,q,w⟩ := old i (by omega)
    refine ⟨p,q,?_⟩
    intro X lo hi
    obtain ⟨m,u,v,a,b⟩ := w X lo hi
    exact ⟨m,u,v,a,by omega⟩

def chains (G T : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | 0, _ => true
  | _i+1, [] => false
  | i+1, (n,z)::xs =>
    (decide (prevGap T i ≤ gap T i) &&
      chain G (gap T i) (prevTop T i) n (top T i) z) && chains G T i xs

theorem chains_sound {G T n : ℕ} {xs : List (ℕ × ℕ)}
    (ok : chains G T n xs = true) : Nets G T n := by
  induction n generalizing xs with
  | zero => exact fun i h => False.elim (by omega)
  | succ n ih =>
    cases xs with
    | nil => simp [chains] at ok
    | cons c xs =>
      obtain ⟨l,z⟩ := c
      simp only [chains,Bool.and_eq_true,decide_eq_true_eq] at ok
      have done := ih ok.2
      intro i hi
      by_cases e : i = n
      · subst i
        exact chain_sound (previous_net done ok.1.1) ok.1.2
      exact done i (by omega)

end SunGrid
namespace SunGrid

structure Rect where
  p : ℤ
  q : ℤ
  l : ℤ
  h : ℤ
  a : ℤ
  b : ℤ
  m : ℕ
  neg : Bool
  ok : Bool

def Rect.turn (r : Rect) : Rect := ⟨-r.q,-r.p,r.a,r.b,r.l,r.h,r.m,!r.neg,r.ok⟩

def flip (n : Bool) (B : ℤ) := if n then -B else B

def Realizes (k G m : ℕ) (n : Bool) (R B : ℤ) := Made k G m R (flip n B)

def Fits (k G : ℕ) (r : Rect) : Prop := r.ok = true →
  Box (Realizes k G r.m r.neg) r.p r.q r.l r.h r.a r.b

theorem turned {k G : ℕ} {r : Rect} (fit : Fits k G r) : Fits k G r.turn := by
  intro ok
  refine mono (reverse (fit ok)) ?_
  intro R B h
  change Made k G r.m R (flip (!r.neg) B)
  change Made _ _ _ _ (flip r.neg (-B)) at h
  have : flip (!r.neg) B = flip r.neg (-B) := by cases r.neg <;> simp [flip]
  rwa [this]


def seed (k s t c : ℕ) (L U u v : ℤ) : Rect :=
  ⟨2*s+c,2*t+c,L,U,L,U,startMask s t c,false,
    decide (s+c < t) && decide (t+c < k) && decide (0 < c) &&
    decide (t ≤ s+17) && (((t:ℤ)-s)*u+c*v == 1) &&
    decide (19+(c:ℤ) ≤ 2*L) && decide (2*U ≤ 145-(c:ℤ))⟩

theorem seed_fit {k G s t c : ℕ} {L U u v : ℤ} (p : 3326400 ∣ G) :
    Fits k G (seed k s t c L U u v) := by
  intro ok
  simp only [seed,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨a,b⟩,h⟩,e⟩,f⟩,l⟩,r⟩ := ok
  exact initial a b h e f l r p
def bump (k N : ℕ) (r : Rect) (i z : ℕ) (t d u v w : ℤ) : Rect :=
  let j := flip r.neg i
  let D := r.q-r.p
  let W := r.q-2*j
  let e := 2*j-r.p
  ⟨2*j,r.q,1+u,t+u+d,v,w,2^i ||| r.m,r.neg,
   r.ok && decide (i < k) && !(r.m.testBit i) && decide (z < N) &&
   decide (r.p < r.q) && decide (2*j < r.q) &&
   decide (D*r.l ≤ W*u) && decide (W*(u+d) ≤ D*r.h) &&
   decide (D*(r.a-v) ≤ e*u) && decide (D*(r.a-v) ≤ e*(u+d)) &&
   decide (e*u ≤ D*(r.b-w)) && decide (e*(u+d) ≤ D*(r.b-w))⟩

theorem put_flip {k G m i : ℕ} {n : Bool} {R B : ℤ} (hi : i < k)
    (free : m.testBit i = false)
    (h : Add (Realizes k G m n) (flip n i) G R B) :
    Realizes k G (2^i ||| m) n R B := by
  obtain ⟨c,hc,dc,h⟩ := h
  refine put hi free ⟨c,hc,dc,?_⟩
  change Made _ _ _ _ (flip n (B-flip n i*c)) at h
  have : flip n (B-flip n i*c) = flip n B-i*c := by cases n <;> simp [flip]; ring
  rwa [this] at h

theorem bump_fit {k G T N i z : ℕ} {r : Rect} {u v w : ℤ}
    (nets : Nets G T N) (old : Fits k G r) :
    Fits k G (bump k N r i z (top T z) (gap T z) u v w) := by
  intro ok
  simp only [bump,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h,e⟩,f⟩,zz⟩,pq⟩,jq⟩,l⟩,a⟩,b⟩,c⟩,d⟩,x⟩ := ok
  obtain ⟨t,dt,nt⟩ := nets z zz
  have hs := extend (old h) nt (by omega) ⟨_,t,dt,rfl⟩ pq jq l a b c d x
  exact mono hs (fun _ _ => put_flip e f)

def grow (k N T : ℕ) (r : Rect) (i z : ℕ) : Rect :=
  let j := flip r.neg i
  let D := r.q-r.p
  let W := r.q-2*j
  let e := 2*j-r.p
  let d : ℤ := gap T z
  let u := -((-r.l*D)/W)
  let v := r.a - (min (e*u) (e*(u+d)))/D
  let w := r.b + (min (-e*u) (-e*(u+d)))/D
  (bump k N r i z (top T z) d u v w).turn


def root (k c : ℕ) : Rect :=
  let s := c%32
  let t := c/32%32
  if c.testBit 10 then seed k s t 2 11 71 1 ((1-((t:ℤ)-s))/2)
  else seed k s t 1 10 72 0 1

def orient (r : Rect) (c : ℕ) := if c.testBit 12 then r.turn else r

theorem orient_fit {k G : ℕ} {r : Rect} (h : Fits k G r) (c : ℕ) :
    Fits k G (orient r c) := by
  unfold orient
  split
  · exact turned h
  · exact h

def walk (k N T : ℕ) : ℕ → ℕ → Rect
  | 0,c => root k c
  | n+1,c => grow k N T (orient (walk k N T n (c/8192)) c) (c%32) (c/32%128)

theorem walk_fit {k G T N : ℕ} (nets : Nets G T N) (p : 3326400 ∣ G) (n c : ℕ) :
    Fits k G (walk k N T n c) := by
  induction n generalizing c with
  | zero =>
    simp only [walk,root]
    split <;> exact seed_fit p
  | succ n ih =>
    exact turned (bump_fit nets (orient_fit (ih (c/8192)) c))
def normal (r : Rect) : Rect := if r.neg then r.turn else r

theorem normal_box {k G : ℕ} {r : Rect} (fit : Fits k G r) (ok : (normal r).ok = true) :
    Box (Made k G (normal r).m) (normal r).p (normal r).q (normal r).l
      (normal r).h (normal r).a (normal r).b := by
  have f : Fits k G (normal r) := by unfold normal; split; exact turned fit; exact fit
  have n : (normal r).neg = false := by unfold normal; split <;> simp_all [Rect.turn]
  have a := f ok
  rw [n] at a
  exact a

end SunGrid

namespace SunGrid

structure Plan where
  k : ℕ
  T : ℕ
  N : ℕ
  n : ℕ
  left : ℤ
  right : ℤ

def Plan.goal (s : Plan) (G m : ℕ) (L U : ℤ) : Prop :=
  ∀ R B : ℤ, L ≤ R → R ≤ U → s.left*R ≤ 2000*B → 2000*B ≤ s.right*R → Made s.k G m R B

def covers (r : Rect) (s : Plan) (m : ℕ) (L U : ℤ) : Bool :=
  let q := 1000*r.q
  let p := 1000*r.p
  let D := q-p
  r.ok && (r.m == m) && decide (p ≤ s.left) && decide (s.right ≤ q) &&
  decide (D*r.l ≤ (q-s.right)*L) && decide ((q-s.left)*U ≤ D*r.h) &&
  decide (D*r.a ≤ (s.left-p)*L) && decide ((s.right-p)*U ≤ D*r.b)

theorem box_sound {r : Rect} {s : Plan} {G m : ℕ} {L U : ℤ}
    (fit : Fits s.k G r) (valid : covers (normal r) s m L U = true)
    (lr : s.left ≤ s.right) : s.goal G m L U := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨⟨⟨⟨o,e⟩,pl⟩,sq⟩,al⟩,au⟩,bl⟩,bu⟩ := valid
  subst m
  intro R B x y h j
  refine normal_box fit o R B ?_ ?_ ?_ ?_
  · have z := Int.mul_le_mul_of_nonneg_left x
      (show 0 ≤ 1000*(normal r).q-s.right by omega)
    linarith only [z,al,j]
  · have z := Int.mul_le_mul_of_nonneg_left y
      (show 0 ≤ 1000*(normal r).q-s.left by omega)
    linarith only [z,au,h]
  · have z := Int.mul_le_mul_of_nonneg_left x
      (show 0 ≤ s.left-1000*(normal r).p by omega)
    linarith only [z,bl,h]
  · have z := Int.mul_le_mul_of_nonneg_left y
      (show 0 ≤ s.right-1000*(normal r).p by omega)
    linarith only [z,bu,j]

def schedules (s : Plan) (m : ℕ) (U : ℤ) : ℕ → ℤ → ℕ → Bool
 | 0,L,z => covers (normal (walk s.k s.N s.T s.n z)) s m L U
 | n+1,L,z =>
   let H : ℤ := z % 4294967296
   let c := (z >>> 32) % (2^120)
   covers (normal (walk s.k s.N s.T s.n c)) s m L H &&
     schedules s m U n (H+1) (z >>> 152)

theorem schedules_sound {s : Plan} {G m n z : ℕ} {L U : ℤ}
    (nets : Nets G s.T s.N) (p : 3326400 ∣ G) (lr : s.left ≤ s.right)
    (ok : schedules s m U n L z = true) : s.goal G m L U := by
  induction n generalizing L z with
  | zero => exact box_sound (walk_fit nets p s.n z) ok lr
  | succ n ih =>
    simp only [schedules,Bool.and_eq_true] at ok
    have h₁ := box_sound (walk_fit nets p _ _) ok.1 lr
    have h₂ := ih ok.2
    intro R B a b c d
    by_cases e : R ≤ (↑(z % 4294967296) : ℤ)
    · exact h₁ R B a e c d
    exact h₂ R B (by omega) b c d

def AllMasks (Q : ℕ → Prop) (n c m : ℕ) : Prop :=
  ∀ u : ℕ, Idx n c u → Q (m ||| u)

theorem split_masks {Q : ℕ → Prop} {n c m : ℕ} (h : AllMasks Q n (c+1) m)
    (t : AllMasks Q n c (m ||| 2^n)) : AllMasks Q (n+1) (c+1) m := by
  intro u i
  cases i with
  | skip a => exact h _ a
  | take a => rw [← Nat.or_assoc]; exact t _ a

theorem count_le {n c m : ℕ} (h : Idx n c m) : c ≤ n := by
  induction h <;> omega

theorem no_masks {Q : ℕ → Prop} {n c m : ℕ} (h : n < c) : AllMasks Q n c m :=
  fun _ i => False.elim ((count_le i).not_gt h)

def scan (f : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,c,m,z => c != 0 || f m z
  | n+1,0,m,z => scan f n 0 m z
  | n+1,c+1,m,z =>
    if n < c+1 then scan f n c (m ||| 2^n) z
    else scan f n (c+1) m ((z >>> 16) % (2^(z%65536))) &&
      scan f n c (m ||| 2^n) (z >>> (16 + z%65536))

theorem scan_sound {Q : ℕ → Prop} {f : ℕ → ℕ → Bool}
    (valid : ∀ m z, f m z = true → Q m) {n c m z : ℕ}
    (ok : scan f n c m z = true) : AllMasks Q n c m := by
  induction n generalizing c m z with
  | zero =>
    intro u i
    cases i with
    | nil => simp [scan] at ok; simpa using valid m z ok
  | succ n ih =>
    cases c with
    | zero =>
      intro u i
      cases i with
      | skip a => exact ih (c := 0) (z := z) (m:=m) ok _ a
    | succ c =>
      simp only [scan] at ok
      split at ok
      · exact split_masks (no_masks (by omega)) (ih ok)
      · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
        exact split_masks (ih a) (ih b)

def checker (s : Plan) (L U : ℤ) (m z : ℕ) := schedules s m U (z%4) L (z >>> 2)

theorem block {s : Plan} {G n c m z : ℕ} {L U : ℤ}
    (nets : Nets G s.T s.N) (p : 3326400 ∣ G) (lr : s.left ≤ s.right)
    (ok : scan (checker s L U) n c m z = true) :
    AllMasks (fun w => s.goal G w L U) n c m :=
  scan_sound (f := checker s L U) (fun _ _ h => schedules_sound nets p lr h) ok

end SunGrid

open Finset
namespace SunGrid

def canonical (k m : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    if m.testBit n = m.testBit (k-1-n) then canonical k m n else m.testBit (k-1-n)

theorem cardinality {k c m : ℕ} (h : Idx k c m) :
    ((range k).filter (fun i => m.testBit i = true)).card = c ∧
      ∀ i, k ≤ i → m.testBit i = false := by
  induction h with
  | nil => simp
  | @skip n c m _ ih =>
    constructor
    · rw [range_add_one,filter_insert,if_neg (by simp [ih.2 n le_rfl])]
      exact ih.1
    · exact fun i e => ih.2 _ (by omega)
  | @take n c m _ ih =>
    constructor
    · have e : (range n).filter (fun i => (2^n ||| m).testBit i = true) =
          (range n).filter (fun i => m.testBit i = true) := by
        apply filter_congr
        intro i hi
        have ne : n ≠ i := (mem_range.mp hi).ne'
        simp [Nat.testBit_or,ne]
      rw [range_add_one,filter_insert,if_pos (by simp [Nat.testBit_or]),e,
        card_insert_of_notMem (by simp),ih.1]
    · intro i e
      have ne : n ≠ i := by omega
      simp [Nat.testBit_or,ne,ih.2 i (by omega)]

def Reversed (k m v : ℕ) : Prop :=
  ∀ i, i < k → v.testBit i = m.testBit (k-1-i)

theorem other {k c m : ℕ} (h : Idx k c m) : ∃ v, Idx k c v ∧ Reversed k m v := by
  let s := (range k).filter (fun i => m.testBit i = true)
  let rev := fun i : ℕ => k-1-i
  have lt (i : ℕ) (hi : i ∈ s) : i < k := mem_range.mp (mem_filter.mp hi).1
  have ec : (s.image rev).card = c := by
    rw [card_image_of_injOn]
    · exact (cardinality h).1
    intro i hi j hj he
    have a := lt i hi
    have b := lt j hj
    dsimp [rev] at he
    omega
  obtain ⟨v,hv,ev⟩ := encode k (s.image rev) (by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have := lt j hj
    dsimp [rev]
    omega)
  rw [ec] at hv
  refine ⟨v,hv,?_⟩
  intro i hi
  apply Bool.eq_iff_iff.mpr
  rw [ev,mem_image]
  constructor
  · rintro ⟨j,hj,e⟩
    have := lt j hj
    dsimp [rev] at e
    rw [show k-1-i=j by omega]
    exact (mem_filter.mp hj).2
  · exact fun he => ⟨k-1-i,mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩,by dsimp [rev]; omega⟩

theorem preference {k m v : ℕ} (h : Reversed k m v) {n : ℕ} (l : n ≤ k) :
    canonical k m n = true ∨ canonical k v n = true := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    have e := h n (by omega)
    have f := h (k-1-n) (by omega)
    rw [show k-1-(k-1-n)=n by omega] at f
    rw [canonical,canonical,e,f]
    by_cases q : m.testBit n = m.testBit (k-1-n)
    · rw [if_pos q,if_pos q.symm]
      exact ih (by omega)
    rw [if_neg q,if_neg (Ne.symm q)]
    cases a : m.testBit n <;> cases b : m.testBit (k-1-n) <;> simp_all

theorem reverse_sums {k : ℕ} (f : Fin k → ℕ) :
    (∑ i : Fin k, f i.rev) = ∑ i : Fin k, f i ∧
    (∑ i : Fin k, i.val * f i.rev) + (∑ i : Fin k, i.val * f i) = (k-1) * ∑ i : Fin k, f i := by
  refine ⟨Equiv.sum_comp Fin.revPerm f,?_⟩
  have e := Equiv.sum_comp Fin.revPerm (fun i : Fin k => i.rev.val * f i)
  change (∑ i : Fin k, i.rev.rev.val * f i.rev) = ∑ i : Fin k, i.rev.val * f i at e
  simp only [Fin.rev_rev] at e
  rw [e,← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Nat.add_mul,show i.rev.val+i.val=k-1 by rw [Fin.val_rev];omega]

theorem reverse_made {k G m v : ℕ} {R B : ℤ} (h : Reversed k m v)
    (a : Made k G v R ((↑(k-1:ℕ):ℤ)*R-B)) : Made k G m R B := by
  obtain ⟨f,hf,hz,ef,ez⟩ := a
  have rev (i : Fin k) : v.testBit i.rev.val = m.testBit i.val := by
    rw [h _ i.rev.isLt,show k-1-i.rev.val=i.val by rw [Fin.val_rev]; omega]
  have e := reverse_sums f
  refine ⟨fun i => f i.rev,fun i hi => hf _ ((rev i).trans hi),
    fun i hi => hz _ ((rev i).trans hi),by rw [e.1,ef],?_⟩
  have u := congrArg (fun n : ℕ => (n:ℤ)) e.2
  simp only [Int.natCast_add,Int.natCast_mul] at u
  rw [ef,ez] at u
  change ((∑ i : Fin k, i.val * f i.rev : ℕ):ℤ) = B
  omega

def closeHalf (k : ℕ) (Q : ℕ → Prop) (m : ℕ) := canonical k m k = true → Q m

theorem use_half {k c : ℕ} {Q : ℕ → Prop} (hk : k ≤ k)
    (rest : ∀ m v, Reversed k m v → Q v → Q m)
    (cert : AllMasks (closeHalf k Q) k c 0) : ∀ m, Idx k c m → Q m := by
  intro m h
  obtain ⟨v,hv,rv⟩ := other h
  rcases preference rv hk with p | p
  · have z := cert m h
    rw [Nat.zero_or] at z
    exact z p
  apply rest m v rv
  have z := cert v hv
  rw [Nat.zero_or] at z
  exact z p

def pair0 (m : ℕ) : Bool := m.testBit 0 == m.testBit 17

theorem pair0_rev {m v : ℕ} (h : Reversed 18 m v) : pair0 v = pair0 m := by
  have x : v.testBit 0 = m.testBit 17 := h 0 (by decide)
  have y : v.testBit 17 = m.testBit 0 := h 17 (by decide)
  unfold pair0
  rw [x,y]
  cases m.testBit 0 <;> cases m.testBit 17 <;> rfl

def pair1 (m : ℕ) : Bool := m.testBit 1 == m.testBit 16

theorem pair1_rev {m v : ℕ} (h : Reversed 18 m v) : pair1 v = pair1 m := by
  have x : v.testBit 1 = m.testBit 16 := h 1 (by decide)
  have y : v.testBit 16 = m.testBit 1 := h 16 (by decide)
  unfold pair1
  rw [x,y]
  cases m.testBit 1 <;> cases m.testBit 16 <;> rfl

def qualifies (m : ℕ) : Bool := (pair0 m == true) && (pair1 m == false)

def Selected (Q : ℕ → Prop) (m : ℕ) : Prop := qualifies m = true → Q m

theorem qualifies_rev {m v : ℕ} (h : Reversed 18 m v) : qualifies v = qualifies m := by
  unfold qualifies
  rw [pair0_rev h,pair1_rev h]

theorem use_selected {c : ℕ} {Q : ℕ → Prop}
    (rest : ∀ m v, Reversed 18 m v → Q v → Q m)
    (cert : AllMasks (closeHalf 18 (Selected Q)) 18 c 0) :
    ∀ m, Idx 18 c m → Selected Q m := by
  refine use_half (by decide) ?_ cert
  intro m v h f x
  exact rest m v h (f ((qualifies_rev h).trans x))

-- The high reflected positions force all 2 low bits in this branch.
-- Strip those bits before generating the support scan.
theorem cutLow {d n c u : ℕ} (h : Idx (d+n) c u) :
    ∃ a l b v : ℕ, Idx d a l ∧ Idx n b v ∧ c = b+a ∧ u = ((v <<< d) ||| l) := by
  induction n generalizing c u with
  | zero =>
    exact ⟨c,u,0,0,h,Idx.nil,(by omega),(by simp [Nat.shiftLeft_eq])⟩
  | succ n ih =>
    change Idx ((d+n)+1) c u at h
    cases h with
    | skip e =>
      obtain ⟨a,l,b,v,hl,hv,z,g⟩ := ih e
      exact ⟨a,l,b,v,hl,Idx.skip hv,z,g⟩
    | take e =>
      obtain ⟨a,l,b,v,hl,hv,z,g⟩ := ih e
      refine ⟨a,l,b+1,2^n ||| v,hl,Idx.take hv,by omega,?_⟩
      have p : ((2^n : ℕ) <<< d) = 2^(d+n) := by
        rw [Nat.shiftLeft_eq, Nat.add_comm d n, Nat.pow_add]
      rw [g,Nat.shiftLeft_or_distrib,p,Nat.or_assoc]

def patch (m l v : ℕ) : ℕ := m ||| ((v <<< 2) ||| l)

theorem patch_test {m l b v : ℕ} (h : Idx 14 b v) :
    qualifies (patch m l v) = qualifies (m ||| l) := by
  have x0 : (v <<< 2).testBit 0 = false := by rw [Nat.testBit_shiftLeft] <;> rfl
  have x1 : (v <<< 2).testBit 1 = false := by rw [Nat.testBit_shiftLeft] <;> rfl
  have y0 : (v <<< 2).testBit 17 = false := by
    rw [Nat.testBit_shiftLeft]
    exact (cardinality h).2 15 (by decide)
  have y1 : (v <<< 2).testBit 16 = false := by
    rw [Nat.testBit_shiftLeft]
    exact (cardinality h).2 14 (by decide)
  simp only [patch,qualifies,Nat.testBit_or,Bool.false_or,pair0,x0,y0,pair1,x1,y1]

def lowTest (m l a b u _z : ℕ) : Bool :=
  if qualifies (m ||| u) = true then decide (b = a ∧ u = l) else true

def lowTable (m l a : ℕ) : Bool :=
  scan (lowTest m l a 0) 2 0 0 0 && (scan (lowTest m l a 1) 2 1 0 0 && (scan (lowTest m l a 2) 2 2 0 0))

theorem force_low {m l a : ℕ} (checks : lowTable m l a = true) :
    ∀ b u, Idx 2 b u → qualifies (m ||| u) = true → b = a ∧ u = l := by
  have aux : ∀ j, scan (lowTest m l a j) 2 j 0 0 = true →
      ∀ u, Idx 2 j u → qualifies (m ||| u) = true → j = a ∧ u = l := by
    intro j ok u h hu
    have z := scan_sound (Q:=fun w => lowTest m l a j w 0 = true)
      (f:=lowTest m l a j) (fun _ _ q => q) ok u h
    rw [Nat.zero_or,lowTest,if_pos hu] at z
    exact of_decide_eq_true z
  simp only [lowTable,Bool.and_eq_true] at checks
  intro b u h
  have bound := count_le h
  have sides : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases sides with rfl | rfl | rfl
  · exact aux _ checks.1 u h
  · exact aux _ checks.2.1 u h
  · exact aux _ checks.2.2 u h

def middle (m l : ℕ) (Q : ℕ → Prop) (v : ℕ) := closeHalf 18 Q (patch m l v)

theorem assemble {Q : ℕ → Prop} {m l a c : ℕ} (checks : lowTable m l a = true)
    (cert : AllMasks (middle m l Q) 14 (c-a) 0) :
    AllMasks (closeHalf 18 (Selected Q)) 16 c m := by
  intro u i canon hit
  obtain ⟨j,x,b,v,hx,hv,z,g⟩ := cutLow (d:=2) (n:=14) i
  subst u
  change qualifies (patch m x v) = true at hit
  rw [patch_test hv] at hit
  obtain ⟨ja,xl⟩ := force_low checks j x hx hit
  subst a
  subst l
  have ev : c - j = b := by omega
  rw [ev] at cert
  have done := cert v hv
  rw [Nat.zero_or] at done
  exact done canon

def midFilter (m l : ℕ) (f : ℕ → ℕ → Bool) (v z : ℕ) :=
  let u := patch m l v
  if canonical 18 u 18 then f u z else true

theorem mid_block {s : Plan} {G h c p z m l : ℕ} {L U : ℤ}
    (nets : Nets G s.T s.N) (t : 3326400 ∣ G) (lr : s.left ≤ s.right)
    (ok : scan (midFilter m l (checker s L U)) h c p z = true) :
    AllMasks (middle m l (fun w => s.goal G w L U)) h c p := by
  refine scan_sound (f:=midFilter m l (checker s L U)) ?_ ok
  intro v a good canon
  change canonical 18 (patch m l v) 18 = true at canon
  change (if canonical 18 (patch m l v) 18 then checker s L U (patch m l v) a else true) = true at good
  rw [if_pos canon] at good
  exact schedules_sound nets t lr good

end SunGrid

open Finset
namespace SunGrid

theorem project {k G m R B : ℕ} {A : Finset (Fin k)}
    (h : ∀ i : Fin k, m.testBit i.val = true ↔ i ∈ A)
    (proof : Made k G m R B) :
    ∃ c : Fin k → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ G) ∧
      (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val * c i) = B := by
  obtain ⟨f,hf,hz,x,y⟩ := proof
  have zero (i : Fin k) (hi : i ∉ A) : f i = 0 := by
    apply hz i
    cases e : m.testBit i.val
    · rfl
    exact False.elim (hi ((h i).mp e))
  refine ⟨f,fun i hi => hf i ((h i).mpr hi),?_,?_⟩
  · rw [sum_subset (subset_univ A) (fun i _ hi => zero i hi)]
    omega
  · rw [sum_subset (subset_univ A) (fun i _ hi => by rw [zero i hi,mul_zero])]
    omega

end SunGrid

namespace SunGrid

def table : ℕ := 4387911807771198774542878576096065218355874187080651840308790740483216163477194241677305927357857474740519536491967340591537462367999724378400065675622652187315807534868972031236437333190860641481751396022967459984095326783206944356028799315542032900477379993303447847822975440527700909679132987393935993413012987705237903147607983555710804309013871268415145652999679833597526202041617587706844971418756893745117219911593358869106979646433594142180372966229018905156933679263431417712603723637601362574379051903491638608967940885816375798472432273209129228728462224975297874977274271652122825245565595182999711955136642040930253402832391872945909193652021848139608942853003911402021743574548208544275125135827250439737301068726703839776468858928221881520418908819099367395669192712228633506362699576471266363844680940858706522624332550462802325973467398910182844887379008338249619180167567353693689909341372207952705871250717855670292680199334487795718902907496545389680998129861340939001316169222137977776470541920122856275817783476205953854145503765311997566249507826855210178517210217250904927225458316574438095798094177735071946659563881003561225148714084829822334336091860908518263085984736745005593906114530140760171326700739409456321501785227571046777560389727379340749161734509286717370909774490589371546629251721376609923909730346330327730284180983887278681961706330841929931872138578535924447407230403131473506525939095620891221834319794930030412201432455579619838913134225696508712950692497795857740861502981013659880305494116947852609856205076997594031057494900984804990535098522450937842573970952314110860402545780046423548278627387993622318271315608957011651262723812853214695235689942329311715287941655355545152278650046284280619414230975328884886759867992266984908781396030129782091618943020874826570850109287547179540782902697900329238476018133512754335185079055086203642388243992565680298240164231518120140646978343795612819142117479753527030272017947402610844079966241287352151908052236064276962987653011292919646157211576679004057870914512061547165918265757478863047355699561041086654562979650817214098810051612950686501772014370228763069967445979579639735900375919573303212202927158207313894205177903947688671370907872758966931732382556100940692059637763173169068977070905846924270634850
def samples : List (ℕ × ℕ) := [
(8,2304198018936023909118877874038376970549964918986305050456773717340767200098373979104442212352),
(6,1601029860147445285430088359253565787170249527462641313335017392672768),
(5,1248109864443731789519335016665450597618779788250604621824),
(3,955937298337073507412401656227840),
(3,868616102815899738949527878393856),
(9,1266746257259276125343486636483626784478198261615130036097713673611623860199537989644099686846054657626112),
(13,1332973244928407773766782442450495858518576520817530591685059884140183086672029560492506656433876042157980733396768353258229292688666552469988519325717280),
(3,477968649168536753706200828113920),
(5,525046217013582167063150589794272045307119375224446066688),
(9,665041785061113072905273838438404561375309974503632642304889621782441484499333152794454178940348924266496),
(42,3261643035118496835736105838287218490601078201911035592384037409854169522571891532149038788401726166612369021379466686647026154647415594804137846312421796768920891400477023931822519080758794870462926713123504623479309145239746545230523497816787410067165213818439755227853609215693586885021420228752607531092594703161651101802402267903825993187798512509255730210642397302219518994994361651263999980818667297754961814631878474225252468436830540432422696461023339460185331083344668969949653974897290129408),
(5,91927283786888822477576726970904553729148618175008307200),
(6,93810343368012171478618759746681985677250428573857562579866253404928),
(3,68436420221857235186581689583872),
(4,71663466473615820679886949614020057040756736),
(7,88906613517608945394052770727375263833469469583430563644451458591760691122412544),
(3,58812548628158587612864915660800),
(2,52666782892379366400),
(19,214663008549593005275863706507205689747781606357145237983163650287806383292693416827929034381008420527829687272626935373805669595362878326668405282761099976190246414627220543808890518772439393180288860017996636677259433992192),
(3,45624280147904823457721126389248),
(7,61550732435267744883398322058238056238591157281244510069703106102890428817311744),
(4,44590601361360838104373722598017810343911168),
(22,197635380518466247244400753762767171618151557253895587331602261973136720116486044092226291014395408268558702086178832912017155078158416043410387994238776965905867788379278897252347947172898207234966697244772904971560773149726876685027569323137213341226015458496),
(6,40430046973419369075624113732685435064746819275289792916717730926080),
(24,172475077566716946313501880890768938374845355926761446501055917444213145678088823311810712031672975977279056047443666353856557013433828918366098482277203309253728571092837328983011138279435554364607619571568183045997965525901255685846156506502064756639739028887849180079496924197793792),
(3,22812140073952411728860563194624),
(4,23887822157871934840864456821500379030904832),
(8,32584618449599226776082837697728510167523188617774260526951746024854779884204536050148669952),
(21,89874165732210825464972346600355727613601428517493144377841536867498107365684538350354292112749775819137858928197071196344566068618594746754019067447542040966194594320440454454159383809022849272695861158791269802625416559349728569206332542943043584),
(6,20215023486709684537812056817342056695758270898918952988184243013376),
(24,86237538783358473156750940445384469187422677963380723250527958722106572838750948950063414020717788785714890946469190308298410643472096300479707504475821745875169042312392470818452699951391726222235784473057614664566302863794743969960344143949267902245547253611674543629770206480291840),
(7,15876180985287311677509423451179458134882213030369181177440885225125388439691648),
(8,16292309224799613388041418848864255083728763136106128860321345436345251360348717156428922112),
(5,11673305877700137308247513744023741764835651854207455232),
(23,50703893085997195878074534320305652912519341119336501811647443057407194542540693387344485327581081298716571795724391854470929489872057422660323863145291617189693312892538755748136807459176516817502592588662313152201892344528320559912196244322915721744636197944240729794560),
(79,1989311846552252990463490927490368001276519324007324667210204412052047639838091554534280473180842703208246119719851765076213272174708531941935567118557816034577110009466070981300190086755924948841492459852978655460861380301499482743492837206230264934213727420706532593496120503430779101643055256252357793032421452828879741000897298561244723617386218607675568696898966317475498627986951024148216393708293340705287617488554328102136003628274055528576726781477946566754876979674770730934612975802348956410776590730157353243593224953089350132247113583556551036471878332168006890339640268137970265796934032293865875573038508548134391034719091978912973350077534155787150686166373509861918781922106064188468405877435167144874494164226946465530655348026252711752458309508977365314718822251285576340217654026250145857797526468375207965990871870620523576311589913480793407800559740202444353655811510471629762067084076198937614866711935671073816373211622400),
(3,1429820745375930887080797959424),
(5,1646235444291045005009264770501577268738977333020581888),
(8,2036538653099951673505177356108031885466095392013266107540168179543156420043589644553621504),
(5,1459163234712517163530939218302176860959077202515710464),
(14,3044675058223931750570773419614095035793061478124262818752288956166968780137036240964714525854670121422794525033684294985890633144880121729854948479783711399679232),
(5,1234676583218283753756948572189395896087017361947584512),
(8,1531755568143553395456885527360336242684292917172461968340929445584556187273566964385893376),
(6,1203275207542239970407181022740157618578017749595675910864317972288),
(8,1357692435399967782336784904072021256977396928008844071693445450089872279212562905991696320),
(5,972775489808344775687292817714152978083125913251908608),
(14,2029783372149287833713848946409396690528707652082841879168192637444645853424690827309809683903113417174351496357737298023972692212452204891032795699290091545038336),
(5,823117722145522502504632385250788634369488666510290944),
(8,1018269326549975836752588678054015942733047696006633053770084089771578210021794822276810752),
(5,729581617356258581765469609151088430479538601257855232),
(14,1522337529111965875285386709807047517896530739062131409376144478083484390068518120482357262927335060711397262516842147492945316572440060864927474239891855699839616),
(5,617338291609141876878474288938091475778318815847691264),
(8,765877784071776697728442763680168121342146458586230984170464722792278093636783482192946688),
(6,601637603771119985203590511370078809289008874797837955432158986144),
(8,678846217699983891168392452036010628488698464004422035846722726514385473347863214851205088),
(5,486387744904172387843646408857076489041562956625954304),
(14,1014891686074643916856924473204698345264353826041420939584096318722322926712345413654904841951556707140931508344561431661961151771234294394713755972777758125524736),
(5,411558861072761251252316190729798632029005787315861504),
(8,509134663274987918376294339027007971366523848003316526885042044885789105010971628173280256),
(5,364790808678129290882734804575544215239769300628927616),
(14,761168764555982937642693354903523758948265369531065704688072239041742195034259060241178631463667530355698631258421073746472658286220030432463737119945927849919808),
(5,308669145804570938439237144469045737889159407923845632),
(8,382938892035888348864221381840084060671073229293115492085232361396139046818391741096473344),
(6,300818801885559992601795255685039404644504437398918977716079493072),
(8,339423108849991945584196226018005314244349232002211017923361363257192736673931607425602544),
(5,243193872452086193921823204428538244520781478312977152),
(31,2082747275046344239992150825956516395480323790674452161543400868697991718207927392313044559936760682948926997796346328247621033405596799285877826744290989478836760400779476845791325553580306745798333036768334389270521479573075783081840356533544332409119236035582646850234227243212559878527445620469180568892606789886077876557428222534370883432239739197933295289664384),
(10,260406401578202427028960525761964227701462528271663023559990046482503216910130017850507184263399119490219455403008),
(71,33440324940982207103043457246836890727170281936496744678835775286667676128938379970768314884665083235553382995836143248441177714555134814851938631348362841654130273015756182399516516814627070774014897813125622243661338771964334772361332235580056863473096829603704581998665444695006319506873446626183452242220045953703048737510695805121319621467483106957592400620799095864103710131518200765904718480735924888449360501513270065974205820515922065867485419333200717732283945919953848429838436636484590696650370918306608209947508868355572473970991343551036077444276565371018616902370176518087319887229992057518582832531176591709638675872944542312984148153212353044547240530859592537629925474784522064655431677673418728736913792691910863643121191929062420564218454326421606315852419927566560653428556044705360509574523278909350414380698751690548927638784),
(32,572501211658058714426548759652348306160906632938703806946892237457673420249280061351190456915184543643333871905055671180381233447073067462096129761723116551672455592720230585142265507029215909734102263288652404930046445477474580951988867699432573066151045592294707086451088153105263075908297836409501108989553344726187564531533185721579700350975084640607285291558541977519696064),
(24,207401488175465211280034408134188252325774655997110064695366648738230329542513185620464102474500483209209139117093196213650994583649447466815493773402559113326516719095141123278074534486264879466935213433172936258229007230468338673962970171249687237172653941680714975258491081487616),
(8,42427888606248993198024528252250664280543654000276377240420170407149092084247635681106558),
(3,25532513310284480126442820704),
(2,22869841857761860),
(23,132041388244784364265819099792462637793019117498272140134498549154609428914926017025250122349663980100442010442336940397088207057061108755127869963796409924867084040722083849935754385543743494714162061548406887368558166626296020166913929611078108420890312309180232388720),
(6,24296903229218381631343890240978721412948831993398560759706828616),
(24,103700744087732605640017204067094126162887327998555032347683324369115164771256592810232051237250241604604569558546598106825626006780851182339902797341262332786082161459448248615463413432992168668156312767563766122376905888139993642820075351713039655861321657911843250659703948065408),
(6,17547763443324378939072965987276090881734610155311591135576599838),
(3,12766256655142240063221410352),
(2,11434920928880930),
(3,12185972261726683696711346232),
(20,49680578953668554088987341895410994860993611130400954499532235302689590244295344581217372401793778854383352865540563470145646106673001828997163595732598930969368449101636845693822060085533668500439520176165039752819004946429916489472),
(6,12148451614609190815671945120489360706501616827640609536284303268),
(24,51850372043866302820008602033547063081443663999277516173841662184557582385628296405116025618625120802302284779273299053412813003390425591169951398670631166393041080729724124307731706716496084334078156383781883061188452944069996821410037675856519827930660828955921625329851974032704),
(6,8773881721662189469536482993638045440867305077655795567788299919),
(26,45260523567589739033970418357854701805063293014091015363542646600798893281619471283113706760734149898696269529919245166530392145497698448837240180979719140543421673983744448516305631597308599933176183334164969287581125971353513770767507144834229816941062675223599487989513353651797324815789195996694582552),
(3,4951760157146092868944793704),
(6,6074225807304595407835972560244680353250808413820304768142151634),
(3,4406534612499387136780275360),
(17,13796820427702265652998517120768996537486349150812135788470799287420488536796556940248850282585280496927942052628227425428261475576128863531705474553240555589712979113567713924071031631427112275472),
(3,3536108022376055885550062523),
(7,4823492486849443652021092190276554397425533079575856935489599889807352269664),
(16,9128934251546638184558905337430122209792720882659211103141558020021722171236840006797939296748560820175074129468486792674785615146662965460823807733851047872249536681165095682392984204),
(4,2807329527100335469455916265836948490376),
(9,4037015497894249979999667869828395184491392718620680276873018712422834865968660307980709358253115444),
(80,1797985968561380804340716947863636927735053491558133366163069897459073700929400214012004338986368216370581957812180103567111413999779041601601152604146262762382331597934221245030782217494375808005502706709451206643116264464875264107676484856846734727164741482776534540300327367773580051533263245835283856660985693721598722502289460833417478827723089020679516806099444994630861563022233378308050282368164798828208124853650460372101885715172330554430291937248453585150053457905508997559809219246487992886450120497793534221139454058029106262614514587570174713089564822103236063009592011569265038500310551867384982658420986019110137266854241389448189923775833140385874847079753969176260028287094436172177625642845336585703779715966668239022937195944789697222187614157766687107788372159937580426320991210563022321556191896746562863968456004417201795897692767568136198529979034321742316724231020521406960559121849839041822454662172538934974791825260961335120)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem mesh : Nets 149448499200 table 96 := by
  apply chains_sound (xs := samples)
  decide +kernel

theorem enough : 3326400 ∣ 149448499200 := by decide +kernel
def target : Plan := ⟨18,table,96,8,12190,21810⟩
def region (m : ℕ) := target.goal 149448499200 m 144000000 563000000

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece0 : AllMasks (middle 0 2 region) 12 11 0 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=358238871229793345430425672512218545935553842483041921153744465472209569388538003489206379965372587855182241827450972092993107073790005346166368871443118472995082952361902583683124399873238525127672632879686795004191242778585666114073196214536279252208321498679657867774280669186998034073085566216393025666072098923530731157623474802828118389940945607185114884701379117481017292881732812415110792887672634970646960027618889977495223835580681195058579428660440946194613486534315831647408795282663602298086536305128217991416693826338704749760658155965592066546079776491688346219879062055732007492093175660659) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece1 : AllMasks (middle 0 2 region) 11 10 4096 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=324602104834664081082354278134838771961666829634435528464880677961065441339616700031531285715949100992113080583844288033095310252997076379781515143224328795757847530412082028089542613074717561143782526229640370973206355115973225637234377577123962538495583132797834603733110199447452766447799768926737740854692216318512680169245849273141202535109018004827460117668703549121873204788669949662711374713586046986909561759004546826355) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece2 : AllMasks (middle 0 2 region) 10 9 6144 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=3209748259161220013097646241748976659584158149121119781208827690086880571288184159619381547947107849321788869471542516206605767138859281025405093732150861199321898505267085275633096429581874428661447778435965688105401004403104457449029625621752406068657333741594092854118656237004002111966207337614576649750944554292848040079298418854971690797822045775262213688694231931806236863681427004647111879694282877619657280539734307003776368754) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece3 : AllMasks (middle 0 2 region) 10 8 7168 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=470370131784309701863349030484135098036143101050645152898275152123230505176843139888487664883210264127248301780844028974740291768778039737561753776106610259420212716628073838815711516315857149034319512974226306865307764080140944877391224537133197931405899568331977434379724249565037577169173478783640359746513424720586618588215079062217559843821944093303715133157579052847558288555883888849585250633963398762656269796785910638070919797184462595374542644827041537344956519079335806063092668417618306812472765562751025728556601694001836041685640939900868438590513888835366842939655890314224622899983110890880202908438999264048691560808931714269358402707019007975937018938926300338878335718404938089324199691632534961129715114985896815282040444398000294117309333705166714510768978688415759765372922468346541410046935494527730558632938406942009929474616480667366198659641034657260855614272470202382097222990330081258064149383369958776042858361808389438015213960017507925665397134733593977342300253473862331340022466808368095011537617985618232264695467648397400428112768434918373187660877412314440083055699054057640183009502395261915700015250087251700532456637989570065288483088423841198968773503405286284724705342659657280700952953324885354308478731646089378858199969140416702382983348358983406587928980234269705152467337031856955460688506996876894115254817914614047108767615180690365167415148777573484637192384975948394614408597755559306352957005216748580346643072444212819517984677839088001359465039634273905652391021552025383916053002214660823765407049835056880793108241044733906734234986158398908981668369933445148746382140234070705479137178732124782988453970249474330012691812361129298582427112226783101017747300829360328624741342265560867089388834554626263874794620043) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece4 : AllMasks (middle 0 2 region) 11 10 8192 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=324602104834664081082354278134837386208086582492343205263591065646254263135871233528727482443535617268007958320112704405642141213629143495474005340649442930706794269839381938782235462872003747311759782302645661682615435933083436170518535220360722373044027518709101843729103145667969043312014867683432444391973509093095178184760393375228826851529359798570870929538097298975639519865333122977076122573774101728076120915693218300019) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece5 : AllMasks (middle 0 2 region) 10 9 10240 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=217161915058386082753646123176508862362146443783921529522565366150409172189369882854990390137517156039947467913521247206504636797139560411963780940019990007670678592695128775153559465442904846368868332018984793564300202170301793709069256230347026714542571869211209746003628461241234489806907302606881420100478813442432873987914995520512021708136108854912343813627841467790009787782151274611) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece6 : AllMasks (middle 0 2 region) 10 8 11264 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=434784264883458820418923973831727772597206358492543376377687588787031905645482079530044796367358939204198396315503229914232534601696669929539560212812454792298706017103724093198697265119790044322961318272131536480049162406025981342582075916422484946072582929245542581323411260507978395100800054369957157346670993292998656673338065006920905209490876171102936291571653759141604485177448760638789251905068558767997988308065277311429183993633823804942125721000728727986798719284660460304349880452806325029325555240986233142235629780419333600205267338093109117269663399905099699863626716383236481816861537183443515082650474789090030746776583434990898961984516007790626783693024121830136756097729936315065235435270545178030921401334657248028822785996611445946414117187479338503254296548216284562374312279678362619167480113218963690679968785630598906285841470693388774977114364532270174836254892901381647794070604286613757289229425205919353285492931263798683595782143015166612039745202039959594475687036157142728081634812388870388963296313127554496982993972214143322740972305773632867428238942914534338616205402252190500358264447730152465242333509817913543044284363655902173878629304514902905637803724169292255139707448413573398587627980641508129576576902424789989538698309428816076951219740475324959083768692585304072928360055228207909341064800378668759102976213504635015537871740755508555896604905978718514459582469756384999977142443133746133657825001052456405497761311991113884244453375938162346669032673466886909311418504453718051019429279900280846720196946764235837488996671768590172263004098541310638415476333082845405360015147474677136711205980309804841859477382201602498386158140138650718833928056921220334099010892404404938962709884245565079398606294709107448356209803) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece7 : AllMasks (middle 0 2 region) 10 9 12288 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=20203736231248420396053048801996755038953631057088726799968609767158271513735205287189895195355382225112140771916818357612574022929759393662971594266403592922749615866993896136623760951933913454682314923560106116555968087965140608128332038308464104309865220058138654984808075344529931596619563396484537477228092084894929782704605554515995405745618310512912057412146435310413648368409517829369539030811105135483911785460650671734886938641368918907382843819044441254745088441227986473130454543340897293698809130144314441831546995) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece8 : AllMasks (middle 0 2 region) 10 8 13312 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=502642221254858493767784648206088250901934057233760896695909959159359298286883464513345396089836751353003922893254676406677656982392556552976128776196027080870102469881255695592760597617689380465955100962324765052473881160979032911468554044104058474867675018547449891794724180387517939588920994699456672627806588810202076048955552263509615317550259854874033944654381656005416496036026941709506697647900955893398163568763356000008796725759282175453691524624654581419303050939274564691143970914590622348547224945034500397764282000538972370758914276400095764104484436599252694294870761809695397654275884455982357570381462072528957642615797398447857364345281583586830773539852019079532867875565994489681110775334555073638136831456310343423630745474732599891316849890963986517201835192368119659450801910171051904559114506444485638071610808887002403939779737881879703336780020242084361463885590934732076480233467404084045915317907514649048838836935003786447821149221469546875116571837512446074853957843558274273365705627402765376692855695723524470299231481549981337097382378014529771980021369110476249949108708483249042396035334802792377642216784653275534711859580389669250138687781670148312074413847627934705191776970894075932888922293818443035893853077861295929419330628804208356856768224019139725426275666482170399274736672319515211887787246288998121395881743260986658629150307905881078349860084652333972424739084618143058238943286223066264881123039932554491423587178307623270771015061261281407642182859828740462100531941203991404958616150347079554406571125045721874389921259017741426219409852251472790140164875273211428761480673898537290656692206325020944832134728329565266679920326136340982301341817814745009072322138023772872230723023247923505742596708542916961980581003) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece9 : AllMasks (middle 0 2 region) 10 8 14336 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=502642221254858493767784648206088305723949611602407042951100499712616174504426982682161812368699720148518952425636818166440853601224532556527106218366877985196738307267852508400714456327865469049841779972272043716859101499464475397757380437525107059624843425913465440372913684263036432861508472426079907774437037406919193329906049389182686568459172293576033846459504862901263041710250517949827438470542246309986431561289889365228128840805948218706663335233983506580327121687040855558897500430173309753329603965072746252481230566696477675578475603030061091412939855480241088624981553283313729064657767010186246342826910111822655231584111453195871758388758742571574698835926593975048191854600248933113195048306665144508359433859542357556739033964359523952397950094708913115592826868602940583890346385649454517700937323150264272354982538816659815177337415913802055394732283970642107477451019470408403807773291493860474439605719963101903396244533291762715948164366358112024359560142758579364913102784201671740892340453750688080030719800975899117511588818069342609753416808407574544034176638362242529923871705140367734544086379801607286632226716239320419570078023089132869113220595677313084021590968786063340769053165248235459754823941205788215505716064015233211412575629450493717025302757366877760824174264275229618473287588978249129841160489024141738412346386039568417503827002918394475401590477438810710839077981218650384707056057412416415018216001920608470129491094341777401932942019931472056980607161150510387856193032369724141200315297002638065528637889659716877345433625253488851573986733572571520624843287609115300339279047619634484387985085582058097220296389624506553717239489260798249996136681726321975056618263437809764409475214784572222062231021492138270153442443) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece10 : AllMasks (middle 0 2 region) 9 7 15360 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=61623183945133689984076516013321190958842390719237071011882745053639771718980117491097108230344977977018705968089696464045301999686447962658195433814469529413978611833977589880757135970322842695340768868256734644794570909485148225164594114040545713284747089822764489340806371524659868529042507337906471126817955783794442301039843708512434299749752014873527082454897333071831816059874980751149879162756091506079045617361311643806113010567435418630978089968819042349531483778440612783584861600629247238855647121890227677913791043503566333559005202056314259941960911161604470141119555899827408130987862677627156714682939080426650017254658386446385819800141580386494235056004762591386306728681716541276750043730262593775378866827883511759174794243412827526943533835875080069312123901310436257334367621093937030799251512523140130398113482143165373042914636587346577324487880699560392844009269991708012837738660465863082545736486116047077988985632696404881362440123884053649034602875803233242365786538415999528344494734579691229008853644466507843995086302869129302963099356852211942492424521780069629565039225119826260248342944199538984963599990906880820677756723050720623293892565442875446175913444425578105761056709628456819468088665446130224715069036921048998790402663006641907126456532628447637725215975747375608170046186688057943695867887315206877751893860754072139193514862892421324348989776470834103369085180118024) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece11 : AllMasks (middle 0 2 region) 8 6 15872 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=20431896399601942272585454781876058086024093997570254538547181089568730246090476587695236918866905696514190844752597192065684438217293621834817206760343175918534923356562916497485746873568662257190474995257248668916749267808535861796266573948156808159279654534856824505606957592887815137719746912084907291121253866536042846378853741921453494542620591680179207250800072638985841873011097413607100117964633437576657046377226571246968026223465296330215427572838737994469631109828229684257969844709117225484246864546345092743288506502623298991525638967792638859225106292451652335017329342473470947403077844891674332695539146998845976382957928180908796184991707267185255252714146487177785487400997294393530984204869714279932658744756329572046867880780980614930845079709856516976567161853456822721892010354491823416701543429894401406638748346050908248312309786519439235262824121980636000531436187728590394547582203080857488395433759701691645362349074951228121793988440712543890028700322731931916752939884873820377975823180677270361895432149723130288715730684491361882361120153479469713600301327193159697285) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece12 : AllMasks (middle 0 2 region) 7 5 16128 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=18441772138384258411320674364284034342904477542921631057539410593960626073360857939783031038506818892168068801807626081645257035763598723763984071037138475605240886592363983309835901618494807497787788643153204777981700441875960964544148321573069675033741115792018506130686554597150807514474819382338007907220438807529776056002666904677972234821156392890058909869249593744896189956415466018151548361736394291620508704158143822926237807127682072946818802496502889701750863355037870615709499135969917137309813492085272267227860497183325529657115107444089319314453378691055009768574673508562727106699237002986770980532161271917718879561300914773931520772893967759557680971218161795630684002555930467591170283476327719026800998907980058204525521115867006213286613675913478030484582694972433139838670003367023118244820823074603778) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece13 : AllMasks (middle 0 2 region) 7 4 16256 :=
  mid_block (s:=target) (m:=0) (l:=2) (z:=22686537219308406272314861305835266995741356294111081716812686852507745017206433695914370555499764592961666364686485174714019939225526298124356916431908103943128954491601390759740604083610425620082829566696336466336534752899655347579657441256837614806142745709785726019331409076887655911262687611482044784295451074138397315021231073398612555120549332869106269792306610109420796450579144902942071282845525879146753465505890183895919053995664024390813987532549340436019625613859381882677342137438054814645734095594641423637549273435376668491854319032588911756964617455865446714803430867821893447877940693581759140986878258713278392313774135354170408143202178308668124210263089260319933099816082016218691774935947266790355612268276283712016260501152493169634101672576184459794747504248720674508215519266980344956625943015490521947442196209631207432169192683803773560704208910061099296478475768285163925623222749970208517091008380433454137658932399172551183634402927815221132808344697047957699404131243877396556959008936022281565097050522529714190388059296624920673567713811836019161830110794569196793603340415188691886915622757687640714624153871427543328250166155247016522126777807487164691121579672139654660538744713587869198327764232806183972109205660941314900642431974738877188735754648470067830740439077420137192936443117244546965777081408005032257825366090440126787072493469) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece14 : AllMasks (middle 65536 0 region) 13 11 0 :=
  mid_block (s:=target) (m:=65536) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece15 : AllMasks (middle 65536 0 region) 13 10 8192 :=
  mid_block (s:=target) (m:=65536) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece16 : AllMasks (middle 131072 3 region) 10 9 0 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=54124582173582189622344639045560057876254871550742087871669736485420499085765692360393227743204700295536041100853935976117915494132373401664710674883245862991544446013142594082844834298848099944280680845324445741160208234258777366067676478775338792661155470406050471282452939005579656189960378055158456958775941559885169311083447265308773298246071817897325117527016180652223358315694129267) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece17 : AllMasks (middle 131072 3 region) 10 8 1024 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=8913747219403740527864569007644727967215643889095287757109091128511901536859774022121823111871578510424555733002432905764960012640317003133205988067796839969671161236873090498359961102267856766669320792623579030900774247116887861964284358098251951683202039781027351627993704655009338844409279274174739788129482017528260783681056740052042933238120115755180477725775480011921097853062553599982074084000183805415528166873563113134456968254683327624946908615149289396447113686793794644099276420415151187252672314984072976863891227423420270196900663036934700899288217691653481187313172998698254933762555361114017347901732298254256800591805603434032688692467324573687839231856956773898196062569803438888483835200156792252948166877528881522742353157291846333568076009877767480359866285014920043697563535209364343386957830840573072089334787004431793999761712280150179857700988163885313664817838129251538459214758379992555241250758164854420056932987559694457059863159538034834226218343149189805208755780103609610114428368103889993985189277960609827626911548509087676888581165834285270653546934009617486059312276712241120383892452914860832685005030930131327586563821484736628501757971458734407590462579399330333251565697174805856692687212232064122122091278525340493133086664115914883619103354161035070660297693282969941288054587711386409380956339174692564579680986652255949749647532803164632081324008822889229775599297828684959962694810916207054093916089064806908407027706235441090558754838783648753730495355657221691943059272777878705196699552785592940778373522473422061246968390280403509731051916327455366087795759389383406999608390106811363560169357565480765260055587115867823033584349792868929757035288986569125878740113462863712296261105098864140609030568573063680717161606) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece18 : AllMasks (middle 131072 3 region) 10 8 2048 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=37386965617333986510735601665063939916905600576906472282811011526915905947905568890956459368896926125934241000387468273629950945528848532852700681855554366764913065221790071982466922433937660408879125914789822228955867531875531745117198812378704135099560509310194664457673439228712342826118630972376381177695533430658688072935174544763606997131399608602319834759217029191137543797710806531959926188589495999885114711792053910628599480531399260799664802670165828092497184361582732364925866949134726583701105346101657742176062088934629746948236813475116559659121813156742102519418143407131442840097268696975064245049871056391266891984662784605451656030566993284630882719650153923599433044949847613481333907112910972729335809611463606577360609415126372389388200792859547324523625564983568995963588184611525154787270855571230690323969069943768834462313892361400660873601254309319539553764136809781416969269875075952530195300488524247310807636759514813449279322490787161462482215508162655587170861854073582318973493636215892334175196467135628020002508057947041581436130967427541744540970843444916372087353891561475941625156224758388505950620302636060382192953253478788459616625986116994308648111563209909890083771772507412588600596966934013948930699328454505758672089203677036505607533114241185340296127831128959534691090115311657923600367110591107515965407875625871470376989249905950925936935419096336052485922455970220440076705751891800925261986621089141623952320416629691457304885260113909936922113790600712421970935772477944284032677408026386262148001673562167064746935317084324911520144860081437453892371540567581601135080990927009487553771964646268516333072351555730336007560663221548874557094551046539101654975515442046693481277567472773498660320258973741422119977573549196) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece19 : AllMasks (middle 131072 3 region) 9 7 3072 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=34741247123012139993979348158177726410504867554802699128021940456675920728097019567891334276849704645588801965814586473796298966308516313419833090832008133838274523142907935166373386559045137264663625275589517312552896806441068992403994334120483502938795980064008042761404209009898148763644521854135126776359659805372891616410513355952074998760647235715582644019853982239615975151825401780576001893683212037854634786452757216706995010681697474625241021052993113135843867707832549712974533451005708194953706897128162692375236821966882247405362236750070001697497095546103000508470880204492690046173201764251780452214921320451112162580367427315285652190907239404589662368913827185172971266796151284152136396709594693402578193884721620762338964729673215937933471762645578026820611995335246895550230883968310936756428212849183956226875946761471228544877765766350564149068190397299699372207028645748427898717104167106570824310570144756519903797402772891143160713158603891908264181775073050050522251354265113428844100207433045020381594187444537493651870336701898385758376008542078497413190755481947078597207699521609130250712475509076348248038423142047749265325175109367765893933123317226820604667281178559610888206107354303611971810439059473840368514196213516195292041751579641640845111554985726381940714554679719233205182966290631851844455206684502863677117923401727361707185674046234514578194476325390423396947001017352) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece20 : AllMasks (middle 131072 3 region) 8 6 3584 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=2879631623286767673284652875721316967913949575186076506077484535909792700852087900954248399655635153871226542887736446303551282583558453717211949818551388973355787908040546320133873222080897604402001814249779748834820915711696401573235440106197445299594866852918781076430634978375930417456968167081076811749334814668695550119855739775335035420381882005924999478578267387074225549526981083845825534687367588573298303770540868096253705856616664958730005907517757502201498832168395384798894024304556329665808592068977833677560648141489337104391928207038397267873443299125490220955457841770545862327157599897098977540259185840038589553718635207269839921820774553440861730941424581519778882143211304069112659560508193958265450073249671774742523130284465338425450138469887333697165655846164711916891315329978141562509794490896244167137274776535253900639438767631679358892489005541289719182085686509329575537269834654338505345226327426861909121005445685441222042298355415044097472133739520076061243737708817795560688304860551998124866908740288832072822042123029353746206443789956364470362252802436589880195) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece21 : AllMasks (middle 131072 3 region) 7 5 3840 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=62908445906234180379026415284306742503454867055262179052942627295624662865830230201557247615543176274549948377747081914269642575670565119000329255813886920494480609933094934817990391573920782585370159778276951816538578788914910360328435392730668049343702691539306999247779136938020636798773527838769071820497731417442903756976066193747892993669126548586423932076336172065790889063051775843528459374586104482360535986347718158017446743447253845439695793108840665493576955505093357536618273298500569074973932206981981266950200407355508007634538641402827166097204491675266130554025478368133990660446588307421962474800018949257234672355915003681460846149757188032952955269160036119933426103056673949298081608454703584968515079637385284956938999258592703057440928378663912048877672242264292347025091595608879812369333829785289474) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece22 : AllMasks (middle 131072 3 region) 7 4 3968 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=14353877657165248487469049936421442029918473644584473657921025631663352094242047191496489965483069976592639377158335264513235949939154782151864280410494744884557490165735076140063814385949570071168269105203580678708351983348566986081464881914418961984773298070587632633994977344119078705172683338062298035249871649525179407807836401608152590469814315014406046995263937343412118569121971112439519154173497528873898232902022967512294217494645321707671099712345064941288963856868522550836638892931273754237151441993553082393713964790706374278696363584091647354960256852814845409626697454545016408723511391897279725791159932207190452438516230066984299808546768875274984245476147824043473323689402908975181523229329925791421410566062747143145306627904917501498284617568927021020910522563197750802874362159332870531559963331328820391482588019938167333169445190495763349135963725847625671467566649551837506389584694382692998503188148154535899883962947856012156359558463616341788189424320756312398514759977709170185593278281604765151725702175894114955833075457429927722755402410929983642694394115120185214106992457480491719448729581774318323415791242480944044057200616231881864289998588881996931550778977228978147782486949266271523523090302997905712054241760946424300015800369884377161021134137388995592745020243207017912119097992283698244394947290076645061868342155239479477228472221) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece23 : AllMasks (middle 131072 3 region) 10 8 4096 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=2281919288167357575118380859839178319313554333287248408598276007934374415116950855990019967244412756195021722745497132299970619749893840683868890585549601255011537993815792567538642084328392483253897031748923276101270855876417218770858652280905100226493032518456321009512063861541673958126799352247907450309645937600581768680030208252072618060420203221591249758506701670471181323312713969902190433102529475805742341285099725069260989763772788814691063532565573222487329616660065804476050089457252553863266691467499399311037483606578080514497439523512571515821286633234785831157390578212434473654369585939153130100120507854046732872779674440540252882146184486070738056483662167413383782772897280263306154534739935884682787112964293802008984461881165699863115474165212142064843204008340153793327290658441431593426817750377745487691932436590233074718379274860065720974894027452545440853683611922244710572130474775358068297235877680996093626987652517390684600622410756400736361885999083137033038235216440538004418949100818231915336663070074607500653039382430894309906874634086282036061485863727969258731483302402831315762775043174417971810251019562792087751560952944189341807500073098033052787019621985897165451506480244243811375692898683424427451583104966463348087248856427356588982400900117885006731575691631266375558847720911857191492011909050317273181436627799974828703052152280646408673222516259037087635930254417995029757116339906747119081004791187799836528902335170634033324227928663997291541508812273158057377718355834226130747946331572981369108153104981580818265451167046602967081617321439785385100904563713535554485008423595316750147239662842715751252071673103519347747407182720292050162200394228194820676303210134405614612761616779287525302347272313512692236354702) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece24 : AllMasks (middle 131072 3 region) 9 7 5120 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=145715351773038310824830266763895908081116852224107105100028830914770580498520389082689859032707173995518016459892123376067655103054916677718702623818153083031913113137678386917724755115898626944307660065624931138748066088938640646409745910278683526836780027834863332893080358295440324818852804118070200626234826599851350900268987805204945080823515744286472119482645403296559467954314968204883378495378924012174445627957462926594831937145111440171430249731564443339629055340521547554431006998426972590806327597356131263182276135853140611938643365866296708287067522431386755434827145207753984626784762140394815085241350373738678550430207111936181367967883401723020162976327969566598857160330749854241853794419282211871702668895325749690120650429392331901302961537622822600145688193201052018273011893786706456994470365482677019286275858562235164984717740272669163299547213957124997811447843442777535367560282039691775032293665668890721608077368392205124605162647686115098856438942669495815740428901117276538020672726539448296012836201524556828154208672463617820343795720101462277644475827483067820513001778208531297222182289053071653858656551212095711035785812534936918296697477265207428632917027278133908617996174393573406966637319718930852426401203147903736334750803235412975879877119197053760660341333662398485309859349402277661264021749636846807226898551813352313950950615033386584173316053272810816510237926524093531153) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece25 : AllMasks (middle 131072 3 region) 8 6 5632 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=23037052986294141386201763113316965208120469917018667165652382043842741428170009996307734035493491186535210606064543094142600393540780551586483330697679628911571661659672555057419801887599221327715498833851882197226471440909580064504594651406939956688991512652598074684023089090397327535165610229790414932730188854022495732158616827188415368991053679630207456967310405698326473651239809106624987233955266247601870678198886432030041574560655905494792884429215808827991366000656173488063577130607379990463288396817942686444573434175008226723130354629790071653352140451181814776708037668609737595034904913993835670233227270969877587958038660787941107106075270372348057110740655950719337320694820090265765894725690268024880302617557787724054418602062034959368970277083400265532508874948272046144575609454065519647407824581320785955174230079319930550058433693929360783156664447206830579617779896138168272458123624645409124410897576867540127469770058956309114506081847582909238581565833391251299487046823712117384076303927341732298246363053029057070130909612380027284994095802627588670252113858148753933188) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece26 : AllMasks (middle 131072 3 region) 7 5 5888 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=3714630432457446196137042615698873820341939361907265107335594910675995565845843017590619071813254705965567131315897728102582457883229837668250796367998199598031605499546303317466972229392957879012670111046636508201100658078335863123811160858721068292137793756305449439878178682348881155681356823547508472778575085561815908949375558988655590772824851271628469527143192076651402768554217990504031687206784347622758898348054970514253811587306286542757149510586492269395667761217859844588849190109320681571493897498452060070138595018396862892273022098908126225622653553333960598086590789168551224918925458549375027751586902723442805218426027828555478469582605086370078962121925669477645530905739758261229364510122005765055896116231397270832885601523945531730465391624576377994183336114780595640102583582189922748571372590699053826) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece27 : AllMasks (middle 131072 3 region) 7 4 6016 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=14353877657165248487384093167004569014432080999761872768723080258294734370705341814088972441328660006943281360195854182552201080770221666055615848518365320357005422064966607100634555126984776161728421300212436523066570560789716155059565869323544581630436586737871773336580465662907659180963705366445553626384068446616085099440531149710087935043666237764199623587836318967743999335659509255284901885145569535814983015719588679849232882271111450410830609938508972141395749092192014207856411774780394319866856544066299826702222327532160535388368196429703390066731142522878179514155648598106849327391523419789462135223236036268456966399563424870335825473403716427272489228586395249133062799915346093467360768490042377570222464709813658381590775628247112452961138717455683505523599620351690211139025138047743462076146348557806580318478582082049775284626566450294235285717693504596062259730622394091356904646635826988178429278813715306607540605937849192727958948587987631873451940869692030312829096121320180690753455660993581303016061139961994579661483290779656019458844839324857176300861691635698549356762567058488338990268095178165416196129763513758281600030779419163945680326482323442983274402959424972181579866042656908777358368686393725053413485186965582295360387550260103414037707917230738795161383300562628886228492503626301425420192389274553375270342661543661019156220675997) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece28 : AllMasks (middle 131072 3 region) 9 7 6144 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=57154031115335616765911097062246868746744601727659792079330480451144966265423620050537133930408636415514825494088503614900084157829855781810032096195659005458766721316140241988883965914944964898953791148806681330762815130976162786208776064197374217585706520389499784701438440644166255030100297650771081372867787590713897550757565403472798549494081327907213363898295817920760336546809794221491975957769192203310169517021955975768274920682636313384723115363969927438212950799724827820027118300609222779703714089442313928679308001534326356484133260164768941856395942785689267990408130366602518711560829192363563144027838742381957290415433754185655492168044772742947033705657503363938230520202779031916539375445502862648062445627346825204412627818369726222758556526240530540843114091850188925147597484502481010988983257725049521906710240293874200168786388394272651074092025920446623697011299168124123306305700463935523045491903691726591211248334999382819183277390649622810633764974404096570413847347627543399701434626248923386505130591291257349898607819392384337736661669170603101165017661331114893885893070191243768607293648501079779490659416284738390749516147743823507401204761528052811640785687621547218604871896308652529584309224753267215276847667920244881046869806975108226141371853355169659432052575558063601600608585980644270351673571555643677985192554318357160305877901943262591283111334246955982200966506284040) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece29 : AllMasks (middle 131072 3 region) 8 6 6656 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=11518526493139311295999081799360602302138375734830663115720446830515729410746662492049173838651143114251428596203649072011857834347893245805184084615993421690607682840115348353792536267092010253322149317316165118482631404504674135366588178124065461603518533882320007707121868010983053880963650492887259347123665595105631195301203722445820123713459206952888626417501710085614278579150547630433948928151845876666422599833141909958438069243892296332558657689830119089118671022306082068825391889157163388283523197052565596328671098477007420862373345773624045130999052460730427509684480178485734514839878571324268959665321855787337198137789588537400596888606371127951066211690130281385828186572169157325509841476113903811182687118491160272076982041186769045955588650670482525970424057056254509824324653749418615936486937597868061951483687170556450227663323798225260034816817743882372569753950009134806681336608963244217807272480633486062505408012582697035197880669752659315155439971728170226430295881307421125813012849380609001293890068798041819713672869385804058713209985543032636132746967475497016165253) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece30 : AllMasks (middle 131072 3 region) 7 5 6912 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=17024046339834726815018055762680216721281147549684867499031677204037463509678466571054056827351763537522330016092297594162843466748377521277941958747148785943166888916960646981680548033853435228040173177913963920474390725879739811940752620567386676080927956619576658736100438210673076238224393665309920344260106753619625371611219120689085090645255400295158533222051318941651359891052455511370546737040194970993596555552227136167239422605663856028714128682712037204113818122320111352411068304528065214862945552567009304150101846106122302957924482592381293574718995903917512000593046865900966639329235597343818232005025236639662180069244358007618149756198639454060007941100812110770280173598930157716590833441964633825107179989188734297645841863273453727665443412582087421632145904263524314816252243742868474919640945891934978) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece31 : AllMasks (middle 131072 3 region) 7 4 7040 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=20722648687478822277483586750997178158845947053674862703873502446737738046114318194826879366859418651772241959669481447619948636177599135444485324330742887924720010387451110939378194906140281249721489053319125563475811834786605854403562420825316676368999703753438883640882956575304989388884943104907264309946033299193256804961984077128230809556652790953835382635183715494806144558498725355010074996485344261502929988400984171161805453803988460585333944017482874976142962214983538262003108519706279936740682926634916726817426868120368700235767656269819711526532716199802286678713124134426963282683828328414217165390972206954297106250660929183886186137407168059195009562940681576612249403911251000062337596384894838010296249234285329558978678684638497192397014969193635852510021344869762084196959171369634361683010324469467636157523328811381452744290857204815254377332903278153884555006381596134686547229966289704608956894465636660969796429619207471138036686938854800759296886594612255725312421507641164203031500273489350200343335951567490650615871230877773673977831747596895344763685235296141672209503372092228426066320913295335221831466183893986144584395302749410906208320175085008696480294206159867938714547059384276094791464493102080429676837147420625986423075681530992739879144525413916894573475950305677000636777510010589871945091778455858704159800752166842560327150667677) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece32 : AllMasks (middle 131072 3 region) 8 6 7168 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=11518356551166636044052054526616118772028038261915795938293969788440906659244791562363649303622813104511790463562765852087057805365902518814368580889411107159192149588354729394625569307760355022567554047407589594872075411188475402333473098971250231391832607822856092259394092627434175533668688962668691653436315238352858715737618627896854900687565075123568187266610005222550572556721714847724863648262137906057546642268038210903807400073860773766284833813678507861805356724279618563236517210712664432204090474496169397042913731933434636827872062879652486614195613672638203293437195359597504847619026885546543153241230645745552824395287717917040233767987560878347862343549100290413312875314087619272243553649748213078065916119033045667276402927188509306644377700258285250765076572592789516306080682663633110096396527305822750770681383694397287965414076956394954016327030068887109636222811114001742590880675888860804025586654311525499052228641705709732782150474770921530970492899416287650855494065191188189306580728550349770865054263229400521961521315189479914533372226636599043742004168629874567873413) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece33 : AllMasks (middle 131072 3 region) 7 5 7424 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=68096185359338907260072206422330807651826468813624033328248182418125725108915683218508082368997176967901591512916059291216730190314827877626476930065410622432871752254408921865413470690519336355080489046800434877528309556424232685388872123782713010468751734686755192911148518930575952626801493440732374666563543403619938203559197964181937328186760780954295213187523429024647912251839427754751683887074853976247421385413831137263306810511819032845352168819864911784389975358948836045329673001684152346504511740415008681936140689031250689433153428552183401957191649575310881783678731436588682294505728816492991835799210504153386475575341397720156986916702371726770866030188548813210009283346720543282298622490990731644656546701807473089562080692639870523673969468430641348502175226102864210281538281498966698205606772529627906) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece34 : AllMasks (middle 131072 3 region) 7 4 7552 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=14353689352355450329250960785466485527479697076091470299981637509945668072654844442382255282458007891733492874837012467735941136193707650705338220833716201066330913873036367045187661849551960649732505660786643998418315181319029951273032649632967591408919502642475348003158455448107636514527321321482719776862507365239200991325690827064373871308712669949829092006965785185524691249279551089895992809520946038346677996714743686603999375774807503483228015824543825331503405222355403619181280808678090963614744011877609484698370904576051818066210099484073000768339611801815504535699252836245985735873981145489881817630567326013700507207346678942021274682637445272310044567371134208069780829554516149044284251194542198429120565710744757533766293008606134209679435263630626860057469426602894044205964474335011482910087853578211020451166749605458376978870588425285956299834704992820375480414253209959448577665941917110798180498270700610819050979055857514280814904181677820338623861727765744629284028292121359560972946489550042117268929769241059522033964658663495552014246143523118562203242274016094933955126399597617742759898154063733637925324638710971943720492582334109609013845612033428460172167242214945486286991145598647836451659080878295828933288680893687038287100962608523322281590622748110916450294583223070489274824623440024617234070739759082376004222466854747314672094873501) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece35 : AllMasks (middle 131072 3 region) 7 5 7680 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=68096185359338903840340759090597322153391813037936848542234135661815502176468718611116435991277192240405109013438688235992147037273242228738222300045152459342295713009854096283021716524398007394444179217521417500678394516520856376684563175026625475643726683265323582596482548508851687507644945251542349833810458431679012940914707540384207831830474112943391796499613814927839815703272791239962546505372815438403986879275458843607567719876689569217248012973643945621876688102185477751686939185690647505533356054050918422772344389011662244197522318375502184545880100518502815213212373752774181455629278802615140355116195718207200845868002220443654289453141052339818211390811484796877987466836259988485131427622645148053521616863905648722098038168330061803627282944224662397083698263085377394167724427722853567556232089525486338) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece36 : AllMasks (middle 131072 3 region) 7 4 7808 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=21044829749186818853132976988694726074447371730513909397433051274690547323953970471151459901133420044410669151881089400700279459103988810568040686544788910413557754039541700561019141826145207695638957776814832282015556042218511934263176648021957373016696671956125413402368495957905165800848692110485916463072899729612391314875391597933249346989261684612818685315744470124591461693905658117725963333996705432301262586661243568033766643036229780588864956330214016363975122509382297262461163321414212660817130950077995968745324596244118281007731723184423504929080888463127212429650478894951892281188095850274572418543887103395227647758520801038036498770153124741358383747546042636626046235977775410852168089541042234501921871659977675867560541395124296930141379587031536498662182397760505107982662211513560555769645956085306390288689334046199723061316925519166998477937993927214143181442183194726313690358337302342837519564148560738995149357508170264956498594047624059228868264936550666045186987956671493205770862845088946860520620101439130865921779311941643735612125160613794319488932473102399532753708993901023522725424726881529248814701238504010828344557324573185941473462420120405067044754302842945841717050523340544339934564915920674575969602495997686734582969959941544751259715603891278448624542170238755134885967468055913727935789667269004082105425604467355977762010498973) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece37 : AllMasks (middle 131072 3 region) 7 4 7936 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=15945836551933086026348366283393937711263516673151186658560860680164200334910302248004024826300754752121569221135813349012556575947315091058483697798907164772686367455946525719091389269836245280659525696640241337959339144074579714233454432749376879835335630938732925646141124779111655886059952701148908754647030942495461471723545453676303661091342814001949383814173332613200069074102859188805499545403220184698032785288550651066758235052607484771442231348552091164772119796535201855583025022534011724308702037253978823335059643850834572114145284363539745633458569928465644353452429732084145575527261925264127324110180907413906208452275493007891044514758129356783877850900907515509572793129133825001713290150747902782819174900228335491304615174592489590815620855776252897111614688984630348471915788237529186838411737744623069609756311402116871369295694055328823330060939078336304864699072666712914481866923663916542263693361769228980147800196234149657256199336991961877975970143280921978095483450316456001572876831908562498187951446313055455132101048196642549512576522274011636578026210679207996312695524035436999478475738100028261655277830623610007752520718819432883394344665105540928481616806456092571923075836276887712342381513072075382323472198815277165184214660876563455016104815572824381785507181050377679497955113614961779121308090604235035362309555244083796348155922333) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece38 : AllMasks (middle 131072 3 region) 7 3 8064 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=91034633983123784404588504849438329884243142247630912388853298742714405415586254707075964227056359972885656721728306816704573827670816657306548214453931967184171177568066900460625331296575842032950660914187736447661922230698434451685159080902497039364410640220324529238978145192744823515093739978753515943187053158303389976495369079657233767754374703179500799729109533007678333721936812677736221599623917330372427178907383883230743175058154420724601657601239183491504611321482163398619714393086510894077667012397493875727217673898837554948439520244280531060465840760562336930621894655250381425837876158784378684949104053331032683283220450733107479272031079233337289984119561702303909834518454963413515689083213956301580372101110864204011843546350333864992130409775591886824065468942909705301760694036368875597315095139008361613544585887856861700660222075558587004691150350611100799155065711392877451793650611662789098294842819083095789439442908981693826602491813742641118050285456893267442527494146986697647822820448328759661027309670294140735730160021631587539245065139545354787543763402054936563119790708469302186586608335138543858310139418139740375199590554482502520476800570093812784447419467950398583950713852640318004408851351088413280119854529473814517091663028230812223525138223078086675317146627112514851978704339490812064916871333762327181188480774416248531475382672205266034852186690477729225788319145875343916) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece39 : AllMasks (middle 131072 3 region) 10 8 8192 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=71309977755229924222215826776179198942708053087963693229002836073596371215460025226140033209031443329682249583885162500773386852897413258414643209692925247211895264085993481937225796678016504453369893680992922896232975798321319742856871007727514342341440458213790008683105581562066339994060040648752370426130576756878265482064009474810012872945799692752082076297429551682597256381911107784000399007481816415099890439561966293538841949635935470400808217389310114688086931913733006636054227137399750315364144424714160814132847860914773281005059870765004016510412113390158313767526100845831164602608600198945474629763514215594148295256878493077919910540409100959382652625067330878406243803334167072506973675990063077494074077470354344691523744749947231105576842928443942677200551969630520703325467023731468211075596406116002320166392712278708254148982952393479257787797917645610214148251496396007295105190488135807112088210592374123525572097042675238150615687579018853139147644387360754784639799430689482527532718449970910867857516656190315962071340234513611267090152341884846475821597462646815249527406878570692469656248385840197160855069004650625910337553044692774698554107842233230633996437394496778533563747220332569607773776114072459564151155192735181346149095018984632357835973314797967167503984981767401330494849165490776588747153163323336770342281288618170820559505536768883102535165064817560157912818414507131915994503931062238534109494210232523751035977542239796850820337361418059629746974340848397242802454057100998544627721981977705009473984191869807540556913863630624615413191694607317562430517751441748669330313833076430469966128815078809308867143457946555257399478724261628076506406954437913818451063460775216651653377951165888018601726246499196818297128075) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece40 : AllMasks (middle 131072 3 region) 9 7 9216 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=71150074107928862707203602362253873221447424325514825205945386100676479900649557997141454614978448847318218070156706980706274401703032417434359250748029553426576634965134646890237836772845708392468777088860644705093505116036691936796658954679435783357783926405502884917488785604342453167845165601097456981733590228017368434424997490017595448425851586526480220117623257718305185556388638214717470315320820736643977416619139601388002066176608900024478868418897792023626240804978167800996348066058186972146367399511999208224058652918196703681625015406693584777456183671489264899891082738389581077567342411762906190138045613746313840950842172333256599011372056288692828751807891687318644132957875517897298499272140793163452222734279572461316268097068263065650980600733777847735035469855694328687178551035683761390522365856601801359910031629694013429877341492139134490040452676420263717417631867537874870788517667269642082748638510108884781472287163723505195024433616354925588740137416113730367879573825040968006823745859128815745940367378664452490410770359877077609633079519634110569691821916677461152216887391945400416389580409401464634337914490840914532650349422786396872935422182000491409721537936459424632419643399888894329615130746988772257915039168030499012644776502830182706589435956584913164855359948621938433886229636322326883196395299214537105320200876223080525984326887041738104484477811101197412484609094059021) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece41 : AllMasks (middle 131072 3 region) 8 6 9728 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=15830414561969684802395181034919321299496592440007234218346796130798274939811563596477245275894529163430921752384037685929083421769273369408856579294355565431830361183726570491460252034324296420957185413948746462372297315082426077152048613426442030710249083469237977213992193875630856774862633773685020894392766548545545738918946315024000579801077854127925664600082959722392205108533385733060687162563518409190664576214372863551614328283231913165223222504637908368503268307340605347568952353487896056900453722354883977419126998447064461404665690209833237867752933524713999559906795819649032067241696909178667506573452205368400204931965813673540978393619655568376621242288116572480308601608905910374501312149881842984495937542157027931349356722661131342092065096371949824509348924337328801366336733742562928355324022659672027635456244083089430987533314846902950754871323016640735113541393741156823035100697355840350243539802434604883887918906121419553799808196178805707570574308732661712473491799197467368003346308927126902182628712522451795075284905009848672258184747695630232397666455292001192706949) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece42 : AllMasks (middle 131072 3 region) 7 5 9984 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=3714630432457446196137042650028469658999789493618692023873914058698794421972310257144642893933102403960561341884018449363016289490971451760784339757430298923251743563317562274741329234374856492809968817753589284399719109452400624563810003605863373467455333176094529206128494869169325614442345852155208366085294814201194689364033567113151991275808694543423190111752891881692781308831060922842227606467986023894929621240562865607882660725122503575656500843730802178509670645365217340094458337536561713192708571780122921913389523577704198813822109219937525889147435646037006067733905401227439494179115489403650385764823262615207714879489597222761034363508483977424937044912020656838520794012346871395667845540747781889195049906584279757390942813980000191594517425600164690301182037546430600887719329583561248158654546069282816770) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece43 : AllMasks (middle 131072 3 region) 7 4 10112 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=14353877657165248487385441604178405875767301149994769072499165076988505117670888524755339942249924121127831585691006703714930070994767204591743402145144927295114634315886245178481623931433656016360897268834893471909401536187330420336052319474255809152133852350103497099338314956197105381740091534332269327813677695546688724015682972327473080511375283938649014196536706406297024861522939493764502182494397890505834336756373724331376050450138694969546965129085745603244783856185575486835596975391209650492788093693215028031241197092569596842046994514902556239944245256148843108689755895501649275839129607775484398848385123320147087110351153528785783197747214766730034297534913793847163278892106097708724518017149051466104357883932146397042589167744788409343228379633107264659730786987647967269235227279590873314698094746281370986530868829846075547734063130678230826455398820236987942472343277480012679643732127864679234527441383756986395278524754850350448767463231708060399127129485349106972719545501362455925588510844364062090805895895252640259067677291003327260752796693848582868910886518895342200110568090458091299128176056872158417874150486833311929181055576574548067016410310400089574432367090690166371223854600396471062634874937341871279326792648435418696202663632306484074231038437450478095818977183121386178756230180767826720709887735920483046230177233967292441035736989) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece44 : AllMasks (middle 131072 3 region) 9 7 10240 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=56212559704134902342578303184478967221668854262972213320428115219037331300071886967766790809587851412512027268538549871542245795238486471750423091726968712608695944187495622359868542099149836149620936614831565413882942617262722049098414506267863179046508829436096680445249417628273736200357547622068162784431602471451350286080102846601359731271325098556754110366817824773577538421161683920972820756788315083803471525079705431878702794663830033789971020293866024009090695347151524809885336890717343588382932361906819108780315322062914765393311058594037845107078374461008161462509620753099267557668676797742204475307224139859761610089401705268619300937804363335811156145337945952288083561443338802744877068909530630700139865932518801279564071432818558366121586538660910893686531458313596944614507201254706963244541691589647857289838445406772535758874148476414086486377799924933529295473351548864324512462313505234268818884576681384917498960045533032096411741836155579862123326527656961787336279351946724633661778759159242857230856904625929828895973931797752069137740186667217047317350395969336905805656492375341658071923167857491799883779641921525058268780663897732574831514300777491654477106805949478882452646201878631061553434129245948583519479084230465910309510592117580112000426457149385234233779388139127008154282197020638981702658851565006030921843449384967358511127389257313097424860399595689833229369342721382536566866966) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece45 : AllMasks (middle 131072 3 region) 8 6 10752 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=23589942257949309534128848596406771365673094184075520072975949930356680825269631278660481108677426420234927208953880930955514822551309258639684426136898314314716842331310036352333295782928881800581086077609091226542290728980411128891652892984954219663766465158423083920654193134460092340253409986886277007991916648209468114702936679999970151137876890955697330904103055227498092371172699280031045090694689576588873036271684713932202189768678511439268273106654959422871886333922354509842885659566545388966203495275924935423457287588296319686715500236066637013231930748044892959155864944042622001563560449119245272238074955388389603231790285713324197509411392178291318063263688015304531735965980689847954924700416002635912335610336541721552811466055870859322602743286723353106788219802363459646776392504862477118079736011367118684387947829995946823972756846024120622721483419149956814445390664908811494961315982007545432636425176262751953838476495198753339669181185986021151190708939712285287888733669377719467494538650798283804351536994018993161766645396146303755606736675384475147287944349801662570103684) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece46 : AllMasks (middle 131072 3 region) 7 5 11008 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=54121193172759291125957775938991251044811644855819063980782853877426281847564823222119329786268302851553934768080238511964601026802231797689753955611906719152717016159367469222834903910199776622118531322893653962280520306381775428899408904424228552434632632362635708507627684584195460944612691691884641680965023670516477455977742487077777528663222578437412572074511058352659443359000422650073511568226736137053034847522320777724199125554643158263081945133169874212422552214106930463102661255485509752087279580271808842071907890950928600472706789075104544730018106866858025482899699349464019472732802356982000786626718406730303066964620251344730838816677680481256879204968058269816154208994079103416931593733145826661741259210476791332444340674850622451975369234996348407264707856079774230958301484643338422101692834685146825474) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece47 : AllMasks (middle 131072 3 region) 7 4 11136 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=14353877657153755997784574552999179904661851493305949147240731966109316746950784593514616348364254231552586375116870134643065907627723962118854786407546234645322031511511894067678815803719782487362980267542339992871783994996156475281729046782677511040064687833274426061023813699870466237248319768395056036028725386071895499874370487293396741907674953707224298241091937455693584635020110741908649972047791091402294912853231337467410617120084390386866185122423438099910463292752436661693196376699475135086955536710833041881860536109934496602123821639216736299342774650097644157266169873624528696851821933006296911645177804110707663639435262102005036935032535269447771304306569594705380272103453488626506709328586737224348835549051695717520210367086978610901439507298947388041874674522873577796013244255844936265096002430063175068673611864326674017195262230518450324069672717255461150423292788832408481938489013448580913239498688461910660906401469302600810466261193780229182638530242237290653241773697635052886828763349508632625873999106375144921835472065424870624252128276243579132017670011992782597005862181509917266919858561315745640291954114249802476303044167780954882522834413573424880025246839301035913344154763416082863975851192221612244347534584070348437558459215709154030027212261506098010391624765863657862120432993203041606409720684846045040367931062346495904794478493) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece48 : AllMasks (middle 131072 3 region) 8 6 11264 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=11518356551166636044014319826692264430154630937022863897141341562595390965109404054478777258020458967819131880330712795035195896517282336986460546327143676110330418485526511592046918077454236382714883815760280503786423412872021525350846930490953019237932833496755478067375301775645994008918299786318200078330956674769452838227803792936379268112052479267043240887899960005934516372279218707647556556173180619773671188838335827909511127270121401332994111704304405227352018059848228600642263747663998221193175332650964209395663341235156430330428090444331481805753774957071186144058474224876272899972380029832289780968236677721764922332570333447565443149137480032190224335540327868159767547440616444629495826628681747874452086126642946344766154279998695257117332659755721587954913136414268076615165968381915558451417456204571172316725029751626281413317605653995457950189908123599569044166395422714718419809162926808452780664532179804760932453595672873515660213259727149734931351403391151997398068744891374089049298684625233206861440806779212471033597331732313240281688722212602556996462039728316616999813) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece49 : AllMasks (middle 131072 3 region) 7 5 11520 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=252917893226202999123657034767493552852419880619633473119985220879643897895095751120123611150989835514336736651899034900451247500070292694000812506499173626598671963256246116559213962892121067667698404341198064828823727189161185533073098416106698853264702488762920420987797906483103195263988045098256670064162855911559328895009274929091076410140776952895559361141748403890980909071178950266883251354081989536817872616759564527356682946580536383488255280344321036336651100775373170970754800482960154978113356064656496088684070295622584261845615433795082815427189002252615913683978761370832739824236639201851747700381899633491781130520757395101133407742927305972962799152162660733701255975447584898891611200111596431839465236089322367657440781816994806502655029388724692333577166279333453120972418330844843997601726561583825666) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece50 : AllMasks (middle 131072 3 region) 7 4 11648 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=14353689352355450329122859315035524822574731721815554246465626126485560629074495056099568521165716277588949693058665504005250482503074878331211577706452431669568467925316742352884889713534813344522509904816963797637768246679552582472930573546356650863087794032698483087951712650675080470132178865946034038945773402131598212394868051322637011186098509105868948571809116981892698771724852230055749719220410848276471858891199683126941380143200123521341665855874548884559547921893802238657016973225621003092964988609075773729598870802270817696234959521039447574226529046957982173783151827715255219850217676555166336112728509494304038129796320721444982016463642291384411967203007463482691230173093961115503438701910601015604519731159327990929681220070840552323821966195552541793267440113384871840921233805447269381784281650884270926831448687947890815553604459256172313700055159828928844127521857648462572248824829657326390025771196147338909004457983936342558625039736609821529134104197698349270896670487210915971670070103119366300155081448105004635957223533236417293278761236857109318007893146663100899187886237283307286062136815164549803142961023303531283554137279389581006246323134757256723318110526788372714434052221673252578051069827022735197802850487016310663695334605621429947199652918965316858732595554347802332248232874515642392508443633592748048927022223215523428451682205) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece51 : AllMasks (middle 131072 3 region) 7 5 11776 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=252917893226202994660007566671336161254463066765052158497554894230774599224949584891762289418930735767602123165335740603080391087212866482078637617124618418739922144229165992741851240932692159751500515042496193310393093274830023823588097966644832719156839504807892660928380121296763847073385941884111969864605592450958961402466124769539707417593395148555172305420317370193973233658557607833552239497024245914025313009584015863998018617372016862559211318241939041752382980992692525170741229550432025577634679831071670969256216091117259917134004500390596061517934739203179435302843158131065764284140739703918658307190343167888721746452236431546734712534030266965332090114926483957863392988313287935349680338399097931499294203460929221824039736491492336304576932957726667919522378470158213223131802301523473879963040041456042754) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece52 : AllMasks (middle 131072 3 region) 7 4 11904 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=79678187528833441244029038694302844989176592805627862030837937076984966001134619374301145701739753983882869163451250608863945803645652428324444177881384593155778188709531868381982419105679189800748017684566313942886172931049875381084474659611515803543629718364316014668655140256466762186352907651595255561948481022432040104633004119173027954830641340058330674793125726081702543942949275082702655478152745581109988159448896777027430750290943994399710194316028602891864428298533621376113167781231481362709794687635191520023942953123363284117789891251384316023744709895792892888641570152444561926492256530078881281562398571787014428911934984458867848510676448810198733102730336038245379920788836400055042755833821975534236044579863858471047472041412971407801489877317390396369256549867935699067054404340716779357647899908157281344596081596684607656953903306016294520544503899866946481900193007263657458219712934863830855525482132236503560342723595658305550267425662605148964320857006152933373303869003826119798308131009820010630123194021808755457899077770209516055877340323407074702364489474308554433556962163417876353144153034436575070017895362066671049252514521247648345469358994931329131561229499968340077027434758210510289571781489918725405511085699361869610195566643060810599677654291325039470559459530281114422195176000217074620833734955694963539006597149516204653071631845277) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece53 : AllMasks (middle 131072 3 region) 7 4 12032 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=15945836551933086026220264812962976891365516031360229398699875721609167135369253481904220731547502046369908793379357103173146435104094602285441849757202379494398617283138802281709489341160257309982725701718806697331273345675440889907742980143766569164766733113366911302156850322891764181154335569764877131811657558674170854668780956888625964655419030190213434407772850925174720630928412870036059831570749443600030819639693116309871032376957866287598051790841358448683064874248295068068419819689884106206243449742558508387335940474298560508725598723301842209256825454878253278576867455238950384657516048934492342975877066454780768938575626412415955688407820660904890594816150385283595589558517256493345242584707465615822797919607886076593696893325192078485448276073694644913559057922513014304273283507550432456416125471565158779236689528299983149927399475344151031308088132033458306157200940125758426147082944736449903327781350638953374267767116992473387706281539715360173265836983105709086603531738203442294527182584921337880768486627641965190021825371423616557166677426426689056383165074882315326767670074706394551723488914307692388223305412897942924496271218184606058827995502059352412718293104797390689529637834626987518576393260506956023189538699570020169626490303032042210698416001234438924277395241354916913430651987517259641548683017611013914137385033734986981166745501) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece54 : AllMasks (middle 131072 3 region) 7 3 12160 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=91034633983123784404588504849553042177833405194115589451121696016181963361823142232639314800444106992655553519440210035484120525081112346641380101163578298301146947166560478653513476125110165803082423524736797243845385360939050294294338887711010073542879996672654147497060636816038144233757644354010089370525199814438547311421770856392540533830077268644647475048672014676955399316424308320229904768576466855886730927383105732276507981603743924224086255218976674348417598103413490485286568862072488852490851128105705657501388173159668830860198658575825307504353087207102906275872914727827750444340135441677776249360210153613789052386670009261510957163280492503921446469805336258072113639557478550715881617544659931728707525531205251490882069796066307083141950417348467746941052322285031006338718051855193602598557426632871207092305758909071676549797764828651670108884300654102168500596542158756811351497273279132234952123285990378870110861295509690390307990353405980655159560263336525339863858940213359005655846158394411616481696785019910580379102900464100782058137522476742323318798546814867669888103232278943955865516270117700479450865833845993735384284245156514896440302309316976934247203018852627845475932158491088050419002423588969676747395452620505426058170102616107753105755135136919152567342600065540378582158572388483185006194525511298031891783959889077666626888755734206799063942610494719982278077339136355600940) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece55 : AllMasks (middle 131072 3 region) 9 7 12288 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=61488268055814073105066528744563591054969541249622121831513358495411253084269328156093447381689323394923956567761455246995449754112596677961599008084642075646934865326685665983880800892305952706151669056882729942468341197267725622001672201214827636315473271140873231962071885712901840288658753010640978949124425813002928501237103240403325625963974021799410243537461395822451908157119543142685639764336390189704739014304315874036614592744056089481389722068637873834523823519162396714162719309228658697481565349493556770928638060761664340066146482678557055909736383253135618311773602684068701985858301441304284507990873180307946111634093703547003802950808577321504300028110009379104461543200020257845775704100177571359701591367923849063920469744181363422875978618666378512880427163385490219424378914417988456168428382927392225010255247855256806370842556985257214858937344877346237432538275849158320090814841756972538517323041444976303891358846410451489222979618100625952373441495302119368930775714023988177722922665129894262358243209681153469753178294687250131770110129074284811724742993272649733437856247497746340443680944075944188653151042510336425198065119006405889408517363106731387765491304285646418940958817308905541223890676759969431663304247898263177756058198137087448527574476723539491083345775303181450889510641800541592081199711899950332181168835305867446349037491256129027167919219273863206157077204632584) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece56 : AllMasks (middle 131072 3 region) 8 6 12800 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=20387163438778417345332547133843739619565160587600448515049458366492356633619584346950523433210767534111524606100441916168702941751269024536991111924468596217677591993918498896427658287081772558001148707219678897906383205989552561050526382177912266605096049026484367043563822866228551838509194716055195828017613678269960358869640842639478566049023830308640511765548463646096975459645713681610511618967350663134459503869337174116879229906276970125369975967602166656317746083651830497859962527322036040814879339232010345763848712811278361118893132497250679583842323093526143369425087905584425680265964612750890037774356164506519874385435129700014331156842492490561099398643639701153571172902248546066914162030860710605281370217834973619540118948177495098717316729363611882799825670973850797360543401074321673120329749834526985911938260632514886550221985646987065436730249459263733781282268979640565673534332993858199088843297037665570991695613199765446992870389720054694187077562215835364405096713967434675370049714664185941003404715860158714553051950592372776985564387446036304387207694219713759609733) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece57 : AllMasks (middle 131072 3 region) 7 5 13056 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=18401396389759938321649645500603991611827806301819731384041392015349270179294658295795449702332791525779840825907723012557160014475799567555523693117850632177615699508521521144444374596891294921938257415253875628935087243147301624264546726646513901995485277539129832771839450673547679762929621982037513475560454581353128372144633542530826652747980593292295462303366761780612782384799774957594427390695267879465954716096287012429411686010187311075788421720933749739876944995432133155521809619889161513303904934172462222334263344459974211729891759477468681356419706124812324391122270346518919327598206969538289331669196568197176656589804416323559991751093366790603092801776128453077854326467633692002497062389157965351331260458413443917676735367165281343329240367047826950962753534911742573095509593755802003199715941113070338) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece58 : AllMasks (middle 131072 3 region) 7 4 13184 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=22314601509428311091977026102251616711754545057802544559594671612785839856410611836045314361148874489568604752505317671666614160073543850932756995668673441111456799284795261854110585479712995348894795818952882248617633188735265801554436080909990703936370287530809009625306803422125250995752690422725356975070510499299523872646503748379072807331902926904721801770603213286893388536183445470111661707377276188038953836465962614819917581149383507275199647404107037596824661586238777358453394624309605333531711731984872543797933145263031562059850017052827412485311458425214934562748084255474992001596664108210338359723775519874042830977763189263331803078603728429803899681916370938569249653746861014186405866833286282825517020418526514059732056145694975985904219840679649654919890443578788167414952068763392784511008291026152507013519122698001894970469197315540254454167968194579912576596919047002351041896764660250622619493990702828285405977016292922639159186570971849033674317229112803588188065802728182373050439743895188796288625623621149931930713298762160245068143372778981705469711340534462847487563950297318926742318849707914566265523395797980642266327008709773801900904170280291242555963843715282719448361648795522221035963169182232085095338604465203758337255143853726305019999611915282305468050106998962456286385058562621407513940241708488867628480576722885651609356797853) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece59 : AllMasks (middle 131072 3 region) 8 6 13312 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=11518356551161490338606814941061961770689230574169510297806067220147567190685040365748608455335111580841993498574525561028975282590156181657146164143512375508073981698797440246027555822047992322148827910731956434545299645332338619339647293803012018663529765860777426261989906077934851652821937872415144427485414473104034341904080469426269460561246746160449304100539521500814630617786948427332668023432757038783440768315925309501690483082633473394681629607782098963449404297944852771829540295002554541130168241380649979069002814464590269753913280737248915231808287866218511768127400180560041446375045818084227053262645223885645242279993709848675741615095275018237701487520876121870326350245956744799616046642450662822723181912579093363113498973887669250793752087469943650808273145645589243798513903246795379484109377008853571920657156634115197785227446395632980168332543683512578664084384541865179854143194029841497914091438938689663575681726327303875527788855637846629751374106772808913022973792309028233944957739559780910748191151229555119046386049668576043480432022770966713024653550528065355056005) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece60 : AllMasks (middle 131072 3 region) 7 5 13568 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=18401396389759938321649637052308978218827459647291195417448675843618886285799266603136798345796091181079230979374056787399313276333392834900298047170390691469610402402528812775415840548079894200163383013080512018307325794693885721242837069751324686057846673654470421808073954764888851844265000728416658116512864472590699869123285336205491239227716899661137372713521364254938366982517277193873854359686859027048218128192710995280269506469730674900281244258960303749101522109051043047454345433478932204176320357708387164769709431727924738341409551256242241306154424036128441570877350542440534550037958650683082891016962392481654238595309914381884918229939629157157941244450965346779396157888921785003692807390458751582242041620507819441516500137066908395387542152108647101613784901433359430931517315654667467394629199734178562) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece61 : AllMasks (middle 131072 3 region) 7 4 13696 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=14353689352346853584965507951700713369689917452904731516710423120266982554206324146130307472824550077724670582114050174019560426031055385767521010259368415045133367698575433202094130676655201902952023946422313876005847379876985656888364123599480496419053285201706175608571742537210933656989658788190563017311140967200647888408516873338775847447187707105425826182176168463666809999838972834025409740221848249088192993242687202851042313831188199834449426880536598978619152440110881966766722101246862133506673193408182726426472176270039538395277002360664977313010486662558880356482476509262019030078572322834361392988254081576060407679736062551360109555878464047732230346370263741951857338841778551129498402052252838265872971621781780717828289565202184514055106031978638090684150549387777062298174956948481165690213269567624302166520380740398859907704125712584553766619445994814367897774889959876164498433558741632283983085861998981828510741085982536648782998987292294935314286736982595931399364693422649347357444676895897376478354242120639852125161756828683416962405918249063795254066638400128156205907224300926462000904505309734050963925502952182073202434956774156068485616167254086754732764740028775361652395499171174658447401640637259250653917607407752835436648499508829203319324040742216011440837925219304425580912260738247981935723019356536807243647413481593408811238885277) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece62 : AllMasks (middle 131072 3 region) 7 5 13824 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=18401396389759937754694160257837374044086977242374631236399734471521494939710001224074495641420369771053733192238915214489077136634718192005408428130792917929821554153530005452219410738182684557408581252047349209530214242702792791456761374847930216361144959432617484189523295070207492457449470469394133215233976778609870163455506976975213829790615379635647522133230101179565449289849289477994063567425409383746607203339984293257014539579681457904658845936968681016363742847374244561200077885448015065355357364345196841343565791535054477941328855326227033537578281279814331381179464077991697746282618767883803494823590738440419670073266800049849806262369823364051427180242220028662353255819055450033615563602448551663338477845991650299806749633585291288717728153478277241180653696320644390327899548473708669115203907858137858) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece63 : AllMasks (middle 131072 3 region) 7 4 13952 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=362188523035936673515174134249698598607126396612189777502128937523946927292937878301380250356738526835333315963411992701600687402565972069217203970705674583727366019553240830537268604573040259945613134365496483287965228427314378025973728339590832162583481593421505196378807056060612504978013123146508522918937447176672745688471792800598414178733939502232062091937604890219385535678531611702253021200835348667392112741907229621371217424472362018405235794520350166933636957266029256135260668765261764941698533145965811650367154650931895017441508041362643292896527581895518476210041251028794730245638067952853253343294028583861059032037443116887932231874231779882915167464746677391548044209924637964985334388898419786600428962760522999070917866488915670057906044101597519335150264173567165937220549649827673549313789703293550260115693475461331474972763514508019707898238373625352848670034091941572571987087753885614852396636885929862303525531590690666537965112256487474787530742646253862598503071236583788427520444132994164054682044809581083997459602122749827342081301620953056763826715460007988967974900360852241998284008390520796810899319285315164227700226966820468268439151567966459807995096979201895966302084142248313390008029873092140697234922867352097012262640951859855057636346676597373974217116101925255288715388600459607261564750011107762036002841343626638688719613134749) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece64 : AllMasks (middle 131072 3 region) 7 4 14080 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=15945836551927385027463284435172522980505060253029894325283267412222110096246150667924605510015991829617807909279243779077373029233176412480047052397557189522404813974878776213292471684935145175328079758384039136282111718112918884077326228328817768981506458635229493902702997018558694840998011625944692758674526803789118327504417184937537264282306383295404681844662519403791600361003097621574779044447871862236383743243117963256887835814056703562704248162359459770005102059566543329581338967942874894817451667305677869139918367387250366925669625589055895529950875784199984391971908060698024358247533117284596966270299845752886499828679413427999520033367306402508931228799144742738713304664290718032430878786791475747202408918090543833057898195515347026923544631487072759151479365375309717924575950929905487618396344698244654916907624244432568952630677186007806046765538044241578429695277547176758733621996111677534411432881171365787108877798412025932233335158081175129715192402176253867379063246474939937613054217853516000094626314073045088149277754485335541454034457239442678948227509346842245393846908147963016810604602607195350781367062165076026520337328443892489300207494588661870031910741373821468148581017621670114807671022766711626356412500120454727982872088926759913424087267419419229890038094052868463352584483271328177629673920399994444706011988354368122152097351581) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece65 : AllMasks (middle 131072 3 region) 7 3 14208 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=22686537219308406272223162354386876934023950765859635786134309058440013723539045218098370656913484223860042011042738717021989314469000610667369398747649267243780813838979367677036539512678333946357431913384136811650146530741727981663380692142171800273880551746811233875125286362388352080177150914674326089219241668122318712006308578071296549135203409647646810309826727783298391294067690540281410773777567721457098918422420605317907726018303718818274730949309209714608770977672867043999766781733339157854937993075752929748078345200346695005317346230238644394090005801149367602799897702320239301132859626645225399451441332784491661176498383491761324369991661661602828322699731658606259160598751250572106861771133381997766134461963672794873140543511443540657380728382691160706283181984648879236241988180176438877909232991768384341198145205669440124337351902560219401747014894545473973862007694828888339680082131817468532316596681887341525142984289990089549981357031503414462512484461302020745132188196919381289960231906253449998073225100628441721119756251944827272044449466104826913280566309211447145276794003597582290537702548417482150103285764640828120783985049877461168178239141884854430264980729759260779141228294151961983765260661673746349690802824389173706477259930389718841134386589830935066256670467387142319005343464790400581391809057736676507281337416018109762905180716) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece66 : AllMasks (middle 131072 3 region) 8 6 14336 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=20387163438778417345332533168153732234788113849734099278603140599335233010825168101615623221002089896039073498555952615714726977425047342476844765608841594157098175901672686040503659222875401385544568257036918094653702238825783588979543355018313968031843914676832364104375344007089765469755109685917031568187508420015518931485657573117210057250425144052356208431253174483118881980884453149382119981080637799218302562753545417941751469810198748014958766974446659135541021233968439878906004586633191880451989050989134844505863343341269408790201809839422662904932838092097398936781128304143818871315579643457390627767460473705484823383030057052774179659939301435733336016293872264855805853744819625360861604562130560455882290468364488211395393538917434273849953421986469778150102529794470216504737887285158045374564477603835556856664172671624668372471217196493619741758058591268849853814827552529802390888674652434151923730256814928142643349389563003186980245191672540101962816057408668719252476697841281129615638989270679078886673385528755192969620852820243366545249336980905257437616534487894085272453) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece67 : AllMasks (middle 131072 3 region) 7 5 14592 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=18401396389759938321649632895211463410502929301012336250478837630470398349176337782009388421429929720226555814702523357083709279825231164623282987016055610229631884831051034362416323557082570272866868866601528477839057078975091489191118720386059672882114418480654492770404857614837021809691924232166764055414929285284786422449021355465904187412455519645152053107676625966769721130590314088522953268522469047147418278053491363856823096237895145827520114573833644263563014183610530578837656903160614810902670372649943256284093984059883794638417484132704339969681311266019837090085541919682505207630187634433135582272633879750535840062157611341286326014891521131687428777706566928182880341680423019182674746882076215050017460936860439461711486808929248677398858700818784244728790810301593593881637695203452241898541391725921026) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece68 : AllMasks (middle 131072 3 region) 7 4 14720 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=14353306646186873853123391609534007166332268267321762773987451360293341321198667634995773418712007919604581559629110760963497881735440125640413745585355210130446046954363918889383067153543940476850369368646820590343628667114443683329956452962015989533625005637814500355086490722513375593666887250941889113983262080441425621899267817756704655166407255718468496384728331940747865865981974148397096864955720426181136625648331723963866098060506598107208732671220196943318259867010671988461636157310668903165309908009284978686669597318895118448943448453149584410071879224018497089646407890083270617037574890288007289637930622752616146791947276757200863590307232597167765021580151688216805853214967873278146577666921630508860228956471657857778572047757559192724152214411835861557032667368203760410181683136554694763051365763132367407105569839748937046936868891349037540181404570349309187307724943355058354024196948914732590743515049662071192860256494341437895970782748134693339272005307950790750271548022238957570166517997186352470691126843721812617710841299368656193693140504449490721427007777420735021961657424551120681912390047794377313422866013855590049922024387467320665975843732359951798048160715616338362679419608499613669939846966515150768818776958521314489258019366241544870463482842978162594290456054527751952118691297402378073240022159631197598185339331917026006065416093) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece69 : AllMasks (middle 131072 3 region) 7 5 14848 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=18401396389759937754694156100739859235762446896095772069429896258373007003087072402947085717054208310201058027567381784173473140126556521756273840300442738538040018232183590157107933272989104449611518353281158531113225112553532638717792339617243073880682498158536474257708544557828601419044505878515894052523546236907943428735760425635962946301893371207739056658705936717300424713828584178756941501846834719191567181501118729035357417180548751260441320905396232813750366264319064652017005267842388368701211150739159376738361429080936265591645184090790557098935645462620883261724958523055174756460084211439506491829185446898631685091887812699130142396023773665199309662177592241482330960789250330841974749221879294422311303777987470179176677030709946771525552281987307252214686930604581102740439166852396618148086793819587330) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece70 : AllMasks (middle 131072 3 region) 7 4 14976 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=20722648687461538296914776866233839209154845605540251655977617340684880430544919008531305028195436387326685763373342169110294865036380868968377562320276336816539592477520522896909819748048659923319692506073975528321933175734532369286138687451058984752185732279424527622370246924117659585400509032017777828961243582938847344515836223750205502700299602159941970599406914535648643255402730324590132881789681533645746135698484240886668027996583868409368215551395872448217590093411582639865127722867558356989245655193517064191597905508551269388405785381256865536893770917783072116912613946680319358749699543535930303945155034422920199653084702732662581226027366887474779785194241354998251279266843116040061171106435404455079319906243885375495744730768047830155921809919344398681125323223338864955720181555174452733329245482660830153441480264046308160563069578719961866606645450331067598184476476243144271261160098832906119465138511994639658877640589106146245730070960389085585868539427147140861600156870208794462619585902834146463235582902973269289808207949058340368993661026165263049437008265876089301197790812849609447702236476876560919516663646262534322852081218385989919136728561713313876017549127052560860888609781040346437612278542966442527761148174043024479000810913730982425225909510751816773146477286663802721407822121741183086526615659360411249802002905634320660767377309) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece71 : AllMasks (middle 131072 3 region) 7 4 15104 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=20722460358947077445773288778558072101723847053495788446603269082437620924640468484169451744885088843945464993865151748969242615882400779028222146302264339108904253732375823768483873722949739827317469264657683393846547742546485576876870137934315498458027709081397130118850467681929432847220538205401059738151624097513468533230203677940067385969261630266010735271252277234105796338768341279047256645847666084463377756345801341188855178381664408227385677514139023594983511825577941736432342886927901207239774024958221337279382455187739144821714863373376150966949779157880728721899287134763727548571349182719592559743951280302879384354782663545274190047351554572711507850932758361730503110607121633768949880329814023244597310493204793599791152194241555606736307064837875967090343578996416444270128083802041491512583529351176452505792709666986173052035138772800601098644370625152156353836654126471165476857343671871118361718925676083042263286361403745730423305214649776283690017076414775971813672432268655470261478302171018376454875996643413497715664145055555094489983314948738356883588922542416314112483560227725779713869646393098707161515642206301117919515465678488276617098600525354033348254847414475628382801029585929901726246832905315649793589389864754686104006423753649957290309197616334712437453049813320234713284258285072016094621128258486193233321741352055320360607745949) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece72 : AllMasks (middle 131072 3 region) 7 3 15232 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=22686537219308406272223162518990945641565553523994907192200955766364036063960240338499279056757870894350128033581538983301951292358483483298152623175160559512517634768832027874957331902718039412977013392809364660279783470097181171966822500983301853596181336954355259634184828410139074231162712618947446994981828322658670166134358322797709473748762758031026256945512232953181096829284587220787671737812704910719147556734016277098731245833948419360682556960956547531782426878276839211460421892800064533416825398796861421360470643838784021169085926373770466354764409023576283017578183455844687621939338123908012692034263900043412153036928793958749927366711554066636483131495910342575164511916050468984840058971321577581708227555548236613118237129034353463147185341165376080015086329154619194349205288655334290762521331680889647390073757875707153405318903084218671139143542408118030515061531610750806968761150043664711279077730501606357806699161360039066700587577458638803238416275422127332825356412557421050008625303218898608565775433567999197303514066208709305881017094769226866545892049336584023323681549094453375192991129565288694491931133089460512901821866541712722348202959667883032742625634645212328262417532997427880909068468105406789048295720277353972167800874811210270600980672738365369568694363490819878914068679257175046740664570699184987280547057185328384231445760556) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece73 : AllMasks (middle 131072 3 region) 7 5 15360 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=18401396389759937187738679306268255061021964491179214821184215978283626320474718851488372625081460814608362055821043972077233702730090989454103772379121674685324313869199764575436684976346452194672631626335678200741039198505300527564634790401460324750592401319950281899385627540065849871663394877265834566330215159763790835616304040858548334524252803117651820757689883550707926119316779801788953281410351597910946260305294469166311634953697013265435580644371106184114970306953347735106927667092217510051685334676103203520472461521805526245075239364755398061027321677063260146133827946608784877983624072971510349023273862119135870493838700406635985482630762516065409940494895577979150155010421507668171728123670280387772044125022083840755933845348667015738474242024199043139857524305911588069618031249534298673564064052085506) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece74 : AllMasks (middle 131072 3 region) 7 4 15488 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=5769796992802725536914503768426955288369980333575243145710184346449978135807795982531123327474538498616083090587549229915170644561716752309693206214297911170918647861594921290133110717252060432258671782358977603126461709554993754642974886203099460687207498484151063275738559955428446927070480852978963994169940035905823424087114148646702140091839673998336105202834254163469907129954640698624292993223584259247881614238951041792666283529958742785431735302917807653098436009613983628650692576321155345820891772439240458839686164089341588233902400429689019308598935350046009194694014583932313045915935431214789457198629650515440815052908635589741597678729996149638813604380017842648938445594479979182110583088986980470939169079928434289918500626367059494870594201947748866709274147645981755440651474543852210178717120343370989819127489854007067762782332925460599917689203357433683522535459806866336290255394848718584487297519845585611669289706230393094456717706148452000893663898987952820095558908759088133750961138761694752785627825737131737049240981718049205372897973428393445226273657022680405518399298718189995019055756977020302838665023393146088151849316482650033352024731788942179373976215819267642650154245044093572191029710932664670208910065153839663749014925081956696488460820515434850062550677495666735548432527169974503756630795826934643677443050039034438893884820883357) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece75 : AllMasks (middle 131072 3 region) 7 4 15616 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=20722460358935584602731020485955081774106907648680920872074859734527068747494545754077733633671423685385131657757327808844870049843142153957363946491119494022133759749150487238055535605592967616690730366531547739483865656193227290104598016210691976701666240838251297255246697414100061104001940012229295003668645216739098577636521056278692524302096578821366328369370688203286427014925851551703976214164375270786744517965771730763831614425017749428811695569842021247029989097717154716639995372436023655788511008200994128558826049706144790932421637046797483235856085433875442052972403863210076852128890827807592973087214346201045018748702755787960159740604699376487688939209201434226509762861086138821866980891307403907670609531589375479511584903197353081831681959007942317136159020488269700297981481295874429045020980472001955062258041940351439088535488495221030667133764507192363962821872440193985009378829087990334553513329695059230175936847985489642614386227136004459484338342925915986738592865427029323399043727956768628014574484114561664588890766427168447632606818473753797097811449701868533902191209002517961736577674944348381306776120248215955300235239960143578849882096609210886617305730364977492716812384542977766890661620378089978966036778771834058801339276369497794247898803214047694584116724828969674737698150208121696987777312206511381150549532102354476957672867741) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece76 : AllMasks (middle 131072 3 region) 7 3 15744 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=22686537219308404869331355002846355466943314910545683339810425314158823827738609936595108120030670806585648153173482477054586044047029768775764253226026429296021658675668420821789173008545242806621590079733406660374458874702445562062501232456577391351484658874214716676305554631069026610220177756746136792824458667490181000362125068401798657475325423278557985918015693699701481802888503989807452125785244236653003006770654917990623013864355864842771592592132805076156860149530988497620416976268811906690868088473369587881280109068064904143482798012407655479729619027683134555534440687867292947812299031995339180621244849574196589140906784184131545407924059261218972945558881322672661838628545260581534818386206717170835512425807721773011239322317689343394281456661933555661960235201919354615294188098583833246804123879188912039947911405323432246383982741811212040587756861183181533439216107857017364108814792797945210552408920398561616007814767910202805166544909414256923115333778717877682210786280679179014431058491293752872563880242983466011565177507531780625100915041863152398259419187707166439879561403970312683251574591151883812572164548741138633031856854422497334055760969876741971567633750034424053303508565510509381361548916157595469134459608997074353450159818238743861796307878011292346761992865002890019059952531983877421979762739518039687316677843926780812028938796) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece77 : AllMasks (middle 131072 3 region) 7 4 15872 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=19130319255895440463923409056946177963241217540332930948837533658110490884386046960699713576446721504361336957347606703812412118922962250412999266790785482927763893809649776959371685376683106638381591069830972212639701529121023480169886635484071772392149278335787681615190284593653122625278668090692706000832485175851251262675298170217140700523005499125194696197209089045955816732130375225884525938121905758009564768161860862442600845899555783623612783301690886079995653755244578800355553029910417434733407824869253016174276705566308810677300674229020146021467957329126328256806092315511803023876361217766403202000404293549761774543583780423364810945958990366902808304724864009947065178182105590903070437420733934924990289537772640221281990261372650417235041070391263292442512131558728627577354336831210301206030228197531929104657809004918430697264620169053054495076466070919783189380504125191378447818911500496730023503431146316104526039665228492358344328511530791446235861515013410799342343046667452257112785782439496228544074860426337762538103690828166947444940652260928721526428789148803426457670650116867226575631467192308291260567764621534133703287038032059380893503605716036271043257936566369620116313197129573627680118582162829081102069350592555912897126040170998400237001681233672782645606615587442652490377446785640603706016948649062107015488796417888153735377389469) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece78 : AllMasks (middle 131072 3 region) 7 3 16000 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=17835897831466568618582879266954939030473590446107445391330003872315830753283936472608703421359020015334284013046456120580038894199429177190287950638408961210449151123818559439854135423395666940949428065289936225288997700564629190781528743343058911618400665661932140962030481034251064421462145981054273415521209476917011543128844287850491611260949830287162091695231132057065912143899694439480634327285374047337037487996273507112126519247949101011938595057461134628854658754760321927001686542005514749157771824494901278700768187545953708904180036149822200247437670034192760857750488547461286123390689806248814750172652591535305529883246083080916591242240813400527170712162757936514975176604217861973859598659101184887043431359401502837053091695971226796336263302324750539708688393142320289094693069418691799505034429581344131122851750639803242418003380260674623282970050373038975882909463828912515615770861269512671313132512593898979588293873667757359241161777602039775858772730151796939589903377590684645874571942515651666002487002110451960491568121428491317681130074262991729308227034809599213990131547948351226231774581215520038406536402730238356583740014717642719131363147893506065471058093385959608889379553043927304657374101187511473216484743547578548847399109212628516408532224804593977302369675825694904982591809696615856142471609542811484804596584920861360175774042668) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece79 : AllMasks (middle 131072 3 region) 7 3 16128 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=17835897879648877042324799626967723324201690975970094548649808337231575637287077987955378699662818835285780700979427982475481288566197805112174510667154318998794723573381513951744755078659411945922388708639883400779522842703047031782984876251958760950581920929706267803468185214275842295334869773372531228660064551948963336872163090037233972975917137098442255920331327717331127599312808225749731106428067053487552186531551775082155069302822054959200559152975605163141043400841148805685281339615118567897664882991715047165458220987739876616692380958989501539261502528549428155797209696389651727098071751269158574522699436840987683683533881371810196104266570937376361976549794403418118087768370775158229395345333293828089673200741246811926050049234423651604112358728124089211054446543894785892922325664683978709956707686733924508773182242700384553218898465531913208969482514750803711774241675081401637193300506096620446154083852932155856415855524123177468914919083583902955257449376824765993921126199503790508092163756097207444502051122001631216982262484248791485095724430235694632222043067121255705428326125845951846493747736003836323796185169082278952911351120248877436677438623962200328955920972071871011902456712674903607243528648202220309268569986801877477598147408353522902851009796880688541023872842083025631185361159099490045637278524647533971663013210313499778520844844) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece80 : AllMasks (middle 131072 3 region) 7 2 16256 :=
  mid_block (s:=target) (m:=131072) (l:=3) (z:=58283800688890931266364511376674624433293980426625558102621111661248608370651289877815762440292256805820218415144593143812621049508289197969068523748667073190684023556661284403198041129456302219124901593603255925901850537283130282132356126879989814399705819199941218512704773075540104775621680529750729352910773261183200315622213167931385671956975849167268991224079222908048211766826032169990183673419504806432351163726681009335534553961391001848975332822714573647372769613951854132467098693724246959490300968458118035319859156458926082496593079192195910944991108768860127642369076391544992246174403731502988508907091596767212747767556715031550259356394701053434018582059824211229448124788263580460439897362690813084890587103799644963684134299855247642890419679084215801759148873372284022304302507324901150467441282476017565) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece81 : AllMasks (middle 196608 1 region) 12 9 0 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece82 : AllMasks (middle 196608 1 region) 11 8 4096 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece83 : AllMasks (middle 196608 1 region) 10 7 6144 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece84 : AllMasks (middle 196608 1 region) 10 6 7168 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece85 : AllMasks (middle 196608 1 region) 11 8 8192 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece86 : AllMasks (middle 196608 1 region) 10 7 10240 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece87 : AllMasks (middle 196608 1 region) 10 6 11264 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece88 : AllMasks (middle 196608 1 region) 10 7 12288 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece89 : AllMasks (middle 196608 1 region) 10 6 13312 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece90 : AllMasks (middle 196608 1 region) 10 6 14336 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece91 : AllMasks (middle 196608 1 region) 10 5 15360 :=
  mid_block (s:=target) (m:=196608) (l:=1) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem total : AllMasks (closeHalf 18 (Selected region)) 18 12 0 :=
  (split_masks (split_masks (assemble (Q:=region) (m:=0) (l:=2) (a:=1) (c:=12) (by decide +kernel) (split_masks (split_masks piece0
 (split_masks piece1
 (split_masks piece2
 piece3)))
 (split_masks (split_masks piece4
 (split_masks piece5
 piece6))
 (split_masks (split_masks piece7
 piece8)
 (split_masks piece9
 (split_masks piece10
 (split_masks piece11
 (split_masks piece12
 piece13))))))))
 (assemble (Q:=region) (m:=65536) (l:=0) (a:=0) (c:=11) (by decide +kernel) (split_masks piece14
 piece15)))
 (split_masks (assemble (Q:=region) (m:=131072) (l:=3) (a:=2) (c:=11) (by decide +kernel) (split_masks (split_masks (split_masks (split_masks piece16
 piece17)
 (split_masks piece18
 (split_masks piece19
 (split_masks piece20
 (split_masks piece21
 piece22)))))
 (split_masks (split_masks piece23
 (split_masks piece24
 (split_masks piece25
 (split_masks piece26
 piece27))))
 (split_masks (split_masks piece28
 (split_masks piece29
 (split_masks piece30
 piece31)))
 (split_masks (split_masks piece32
 (split_masks piece33
 piece34))
 (split_masks (split_masks piece35
 piece36)
 (split_masks piece37
 piece38))))))
 (split_masks (split_masks (split_masks piece39
 (split_masks piece40
 (split_masks piece41
 (split_masks piece42
 piece43))))
 (split_masks (split_masks piece44
 (split_masks piece45
 (split_masks piece46
 piece47)))
 (split_masks (split_masks piece48
 (split_masks piece49
 piece50))
 (split_masks (split_masks piece51
 piece52)
 (split_masks piece53
 piece54)))))
 (split_masks (split_masks (split_masks piece55
 (split_masks piece56
 (split_masks piece57
 piece58)))
 (split_masks (split_masks piece59
 (split_masks piece60
 piece61))
 (split_masks (split_masks piece62
 piece63)
 (split_masks piece64
 piece65))))
 (split_masks (split_masks (split_masks piece66
 (split_masks piece67
 piece68))
 (split_masks (split_masks piece69
 piece70)
 (split_masks piece71
 piece72)))
 (split_masks (split_masks (split_masks piece73
 piece74)
 (split_masks piece75
 piece76))
 (split_masks (split_masks piece77
 piece78)
 (split_masks piece79
 piece80))))))))
 (assemble (Q:=region) (m:=196608) (l:=1) (a:=1) (c:=10) (by decide +kernel) (split_masks (split_masks piece81
 (split_masks piece82
 (split_masks piece83
 piece84)))
 (split_masks (split_masks piece85
 (split_masks piece86
 piece87))
 (split_masks (split_masks piece88
 piece89)
 (split_masks piece90
 piece91)))))))

theorem result : ∀ m, Idx 18 12 m → Selected region m := by
  refine use_selected ?_ total
  intro m v h f R B x y l u
  apply reverse_made h
  dsimp only [region,Plan.goal,target] at f
  change 12190*R ≤ 2000*B at l
  change 2000*B ≤ 21810*R at u
  exact f _ _ x y (by omega) (by omega)

end SunGrid

open SunGrid
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1.H2 := by
  intro A ha c0 c1 R B hr hR hb hB
  obtain ⟨m,hm,h⟩ := mask A
  rw [ha] at hm
  apply project h
  have l0 : m.testBit 0 = true ↔ (0 : Fin 18) ∈ A := h 0
  have r0 : m.testBit 17 = true ↔ (17 : Fin 18) ∈ A := h 17
  have e0 : pair0 m = true ↔ ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A) := by
    unfold pair0
    rw [beq_iff_eq, Bool.eq_iff_iff, l0, r0]
  have t0 : pair0 m = true := e0.mpr c0
  have l1 : m.testBit 1 = true ↔ (1 : Fin 18) ∈ A := h 1
  have r1 : m.testBit 16 = true ↔ (16 : Fin 18) ∈ A := h 16
  have e1 : pair1 m = true ↔ ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A) := by
    unfold pair1
    rw [beq_iff_eq, Bool.eq_iff_iff, l1, r1]
  have t1 : pair1 m = false := Bool.eq_false_iff.mpr (fun eq => c1 (e1.mp eq))
  have pass : qualifies m = true := by
    simp [qualifies,t0,t1]
  have done := result m hm pass
  dsimp only [region,Plan.goal,target] at done
  exact done _ _ (by omega) (by omega) (by omega) (by omega)
