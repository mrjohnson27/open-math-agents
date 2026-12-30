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

def qualifies (m : ℕ) : Bool := (pair0 m == false) && (pair1 m == true)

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
private theorem piece0 : AllMasks (middle 0 1 region) 12 11 0 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=523566696857917465422206281064361389890354545900326155550606726823929829126053883066810497025526028539509545560245388508429360374972988862517677912658966420176714284035887458861102934106320921686515297922757483218389048485188768031463319063426143068349018647706585180877886202154061460801659876405265903805252146167876137774121827398957683386229628844499876009679321158806256075743898537260091155584624837668935055045603775383263851806363695553349951890975637677130824541617919769673268142431554842832818881686295522329535083727105790348636194199816283386790164531059742793173693470025909002172174435459942128551337913415746874562123273918412891628765301) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece1 : AllMasks (middle 0 1 region) 11 10 4096 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=1298408419338656324329417112491017142447496409472063343317135866697912638215208060229578658135975995802806624812953473249870730353980237311131366121249881032702223788733751809689620763057537129976916979885328680003625355823465959590002774830540522773125680961000451306960017605427483563566587669519395614205639370873891157533442623559177731207103218845668873071871979426726584219993585325131216924322317445012047806402702907277426) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece2 : AllMasks (middle 0 1 region) 10 9 6144 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=27277107965088044402975418471555775998092277680725790734957924204545164846932026470568983547961403318612660217515334199331259063213771574322784632120959253263158647177973115436541966250509246072303254338504433736813615854372561028922671917565203677411671046343273218210248188158920330688604279617476008982204740003995154025015801706469237861398821929253689256301216947393061843179212862926601931420325847879052844907179363505131698967623307388755233964011064813454969144078356750800598450145117487422453664793067548943814506003759858942325598608815884761489033856609644904079144114515657251198572099112367208010425565301) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece3 : AllMasks (middle 0 1 region) 10 8 7168 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=1881480527137238807453396121934743984338886852405660121509467756606500997351479544955907440685145176182550833950702217872093374776905899861033332152806841635120195605095182488354876372496089050069553875896563039097972165343580901852740341553529113609026645059017180527639289202033953128914174148769777805772745074728263018445988728670067053108063424008745880807510213578677790719759820635709469190164758913233457852907371815849133790340730387968125432812373359189412296533977832176086787920382460081638867307821556804900105171385300296753649525859084588346601377468030653035395741794268401840590711536160380671961039594624519850094950759207066473609400308220057471951830955943919760708369275829062139514866914527758415402701175236408859780589766402778646232105279030903834391523272489763841562371859564180113217299354900045637674978043415596943987345594219915350451032132929408055531865376413643875788622284083661457968921769640270735282762132174166239753156290676120936694849217508560738449098369098329641564383272120039688102795087158150331916285449210957681055807134974739608955087736947069637261130886285438914857503343123531170882308077255405212702949643789768257020943112533566469238449253350267774906687317720591832771576387524866986807535562263751771340038004148367312893898321379262480557485811929776498693504830629552465028053154412653501400696675810882468673630088531467695384467907960759472367065277306146700796156515080241163483415700403673843913865336045264746366856296459675840994798757654020500557374448807638045724515340339279796670615639356069416113025358179197598400670773581816652000157461984476028895031251142720528149107181732481583400290714172180063854965754031545891531053824116464472011934943004479158478489598847509330513564309507874310220612749) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece4 : AllMasks (middle 0 1 region) 11 10 8192 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=1882374158557692565405556864979707762173919289480559390592898622560622868326065423481118688171586609373705277810732398521080317207487237830534721451667082518128975983940184881480095946992110168309273293211735073181057117905409963711589599606364143187848213456047419142550621624045518232545850120841922257578261503030332310758007799080625254171428552713663932183753445055920274646559532494679823635129607390926724964920868447453299) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece5 : AllMasks (middle 0 1 region) 10 9 10240 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=54718127061811230226569229657352840180910394592410170126051540536944227798289275434448376892712545888723829571755005824865746267478896186510952696725127029512564962222461509286553063912867387696683473434697950099966422248613667616500927272426628881344574986279497101637332566947404080316600334642790613932134590799735483759351955161136726423662627798501460821798080497247605472491034657947765) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece6 : AllMasks (middle 0 1 region) 10 8 11264 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=27826192952541364506811134325201834968206952647917894507583291333108411126170692484549941493880342502096854053048485359801443435461716343438680357661705119320180677728409425042316329499139306848186793825004349657303179477793130115364417111319144949724173099600815963177642035134430362938048342752905611898660918614763623726098641157727729162762636197339466116533459051920809766303574019307335459179147505263397044229592008230949425087300744736964873460120943068460268069805257117493864906880068107068884224195698812177114429521097740025903375185280694093678683592913366212496724556291099464411566520677308970150037272039656706120340007365993099101669388194291115201121464674985613467186970494756727014647253807659375405477019380026869874903630416363398760424530420847024565944727891633296371363316041935382673214997660905099562219895614029360730991238599886664859632706361219965438114023456922166299231655552804270361157677929395103797329174882186262785698474863547607010865234273498923243018433365251728145000759525974387904632296294012449574438563355860315164701060107385438176766616916356002527735912365432555693033816581323558220684683126414061316991593084340353755295214084111816606486723369168260066209067565004418034641556920116746812420992272033342044486931043515430502930026922890126411547623203522596571360114889452121390848045259218064343190201782414188428889756774853124543732716653376936166853968517557349133685997317978991358991056779273474053641544249816294531611906285978791105568403799535694730437691430761805906058148286187109793571752142079177708885295983091279659269083019081242225390765595483795305196339193026830594757868346327813030416019265593776699639368504355721490422031079201103413407154732185148326138577219965803771498890669525678695073907851) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece7 : AllMasks (middle 0 1 region) 10 9 12288 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=1356131042309276802962239446486345889209951822115362408098292629854391020084242507169057989829569547909039514318391040086757709525236360335024583343557491939466253243269626277051085204275932305140579850799183607642453595255017468593059737775948354491477267878911786024251731422866110479478142904195436313254558731951101599012608038037594346527167205733486732458764105886689867200660765857495962331762723369951346729729716114377951182569159435745366891763559078651728579925571478397232547604239972317606748695872283719106587937537382945617634784557313332092334057909474888211374342744968667965018390990092857555463936403663137245853281129711847698317768568676918113623387201457977931289154690773813106525878965581819207715916583848480558025551393933510836339) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece8 : AllMasks (middle 0 1 region) 10 8 13312 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=502642221254858493767784648205639148950512669284530774175001746187754149098114251179606211344679346713969418202492406890502211057395103050123507905696079162688751690234886239378834188525340900752987769389736670602763428208605519790409906299685780759999002169447754266776065243155001556390489410571261776655141328878857338638097568139275432326660510123020013088827116071220679002300251222995816133509688600887378026920782023163287093863118753752532225302458616584777653418762598366170208292689949595645368646186640655503067555481893182537719951035102930617478184002395740088839042956711238985191221833015070485526458661742545896588928079103895967483102557227683678904793077193574472188119822725155265202667685181505957741620885947404035658335625912401308160080778823277944686197697075672139144569902980468661547203413373463441458396477879957165149033826864016922275927029410629887780999740241900902996961005922752634940595775759219557576683106009813557271290292963456484124823114681988949414952919797847614452117691785933146284747850644717118870284225860687883241020423092711468307027709148305999003391830105940530241959006682578982333361989290862801851268859139779194250128127169040965544866426724556865103737434482915646259910585009670210317752101023608569986473258509949330443768138062711459865660226489218333546980923040438650704123194839657031072404147271839950228177525125776519836417848725811739172563543602614228354787168787214168413844076584895941988962532629043537621518675145060630834614360002800785282517233251248826834772435758283323279109032291420842025233381688918504121297294011288489903288605085252745232448452797006168457122872049433813553751002735427202182104610915454190686583098657620584477245636594365571854318672505750831173834896351501749018887307) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece9 : AllMasks (middle 0 1 region) 10 8 14336 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=502642221254858493767784648205637449468030483856500240264094989035484310155661153003571935466431731177926883578455885259177105928209348128271024533766450968052572842375158855914246111491206392460252086492654242522573442495277747446672308329094309919484598962496000267140838540371316192618937755350509658591494725893458838161134234914947965409244780312439801489007889575798945219918963090243944999909965683377177809817296810822166622663139901564563907695709339310084530630388011555013327819130452093313375445996044233153123072608598227170104951210157583737713112009731590185907413058930259007505814142886281415670932243646797624258757461855915569542127177504452427925505808515252105661079835219015550993172048146596811375429942176313567492549041284816193406629633384001148202568494225859544324568393818724180044550716748753959591452203705401128303656667954458194675314830276786594510951580903466178455473359456770516616527317484364354302777067547098465554930836570168258708158404627682260487535824136783110806625911662522651901257325284097755496006313595305381367161859580742602777050536543675775283626920743239158627040946780680910445822993462286307496940906714406531296017444900501179992279310116003154396379475406520293355325222525737412607818634797013156728057193974543875589078412108672551178975663841098499024959326661247117417293562408241986729852022213033448511749669038721705685601709197041911460179062568462085905931498269421282064169007510441182952338407851485820951796820591036866918142438610194423484221169551379119840510140560453399488103123305626972374637712914067149773577778472071299618512600824222947609800671850908394114851546513003897261596296848718541517895318174774918270418372854939370909402034867711619101416257156761511569466815190829402703463563) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece10 : AllMasks (middle 0 1 region) 9 7 15360 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=61220106122560820514949908159740532347074202745548770022960736927472764990371087511842083347291870597826853177195279517686405104999960608022056500730061332261826450399181609114444234142748176232562032432233075231020419359741352012869354604674595304181420695101532566545176845446254247195466651401048164457249803739403682807054490878085188052260179388194125863585611517247439496030471746470036830981501639720658166655538928638814460415623321166839638783918676986845759509320152221807967643542984269082694520630267252510249015941713477934939181300959716232333802774779678871530050429005712038837477365115001619601849499462452707758434230592565813461429430922459274285886072559315608196949206199718510440881223589385264574281381642743879716759349878114090211848226329812403832571566526652538911317660993409884045806730870858160857141060037085198626159159282638160510948001278353775984207588626333785857140273312160489730521019647549003214924899125231395379643691858337356137270715746508951184032291872003448745707490449410905401471590467896059768087195870930881431795593174231459299777296578772252096542777743321068346487063337188128756524882802700423491588396193928293915868002369928179958291966501391182321169747073305470233016115258550632971559779924163113061132683707340994173539659732783072278372930906340179881689628969693206551608390048624945395956697009393046522551841479872667859566174282948753175041862206472) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece11 : AllMasks (middle 0 1 region) 8 6 15872 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=81727585598407769090341819127431687827720562935648148877549735337654436199906102381164634214882317937712798288726334710425709321200663734908957786850050230780685354192888212713468855464009562833685679595117685544671489206736345337815136501646491701235469146441384026640972379973443584802302517540411779437966932507588659663335476347375651725972226578413971804144236491408964161404123508420191282230432945503782963893573084486804888335824001761363374958375676399168602712486980651987741535535745719070689715745730159370252569911709009310813306107376248898847316409466068019660780825118879562307644818174094963956301293584879618976512215778312663072588766754671750523849750123705047226657018886381612114823022034424996569670140549413011262378680526732539445614620718906134875641831917268542582249379917515087539688020963208994794022023240225429948836520359276905059006122067588461449550549980314989690628415815200767343889396549273956886213933010151098025600183333683349148124383850328644579756353335806096543760257578500838818210965104755160730479911095067725908169489594465219300401422434348551046021) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece12 : AllMasks (middle 0 1 region) 7 5 16128 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=18441772138384258411320674364267664723784296073469347638392615243117092790006486143429549106793851825796479314724908827730067190824607982307698003182593743117375452703863812985056724229365192086591757893751330422268972401630488622271545369893506804585825381345762166520552644065687585390536852453958361913411301444122661163024913986786284445003358042796789146134635398109925392902332405095275333538005069452261606452351758415731121114420313246852945599934076304254672696870929998818934848925562061516378407651971647703893533738249968313651196572732285882772174484551610387342924148680357660034390031358465354979827100889559302960578363299346395244535868925143565679131948849210684546215185695397455046853903995192543952177090406764425647822779601522026376691751758368358380403593278374238419458577869616911325409832315585282) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece13 : AllMasks (middle 0 1 region) 7 4 16256 :=
  mid_block (s:=target) (m:=0) (l:=1) (z:=5807753528142952005712604494124080405055130258510203262024300677703567818453735150000935329308030879275760508958829685441475011835284031479479772182005328367904196416835579208958516110783000000310609964558504742273395926850856473118683423604334416771882140981137593932639552414396354297937841701579286575498260171330249008043809960312459283495634250056693900556994748231113045002720015420241646647450832072964635585967643471407691028442102349967940924398831224848579088660062249523473419244337881744657777648631299815476679377856651637804978674131017068895224605868933906085376791712839179719704607800681563843921239687938109346912278011616664816328659320414211804639578161483376048891127128627362487285517741781533120865237830254813965730954663246940883296475231821330741402989729577118468849237877945036833850274021982665694036260227875178880450650394337009471981536181474301029281418060543416038433337655882241968864127891725928020074867246702597337542697377306295934062886162655719920000452671447659328033724035714101184987813194212613928706787207278819322036165675853832867397869310124633601942267017187637609905266353146295400053028232188156498420546018744313065246139661743099321450310299120445159285309713552111089840263636403358081542649409620077681568869790206760643548810690381070248893235271637632021383311412483125542087923871269974527824451396415121095671521675169) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece14 : AllMasks (middle 65536 3 region) 10 9 0 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=108249164347164379244689278091120099331688117977744343754644618181077328296804137641480535717413853491996095639854835487999145637809211145230696414475074158491896053924545464944846387895676645633249665343701840683776019198235902614744586238670231737696106874953105736760667428002229173400288188974041650723934546814958002383696073998523114380251709734910811152492364580092924333040771006579) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece15 : AllMasks (middle 65536 3 region) 10 8 1024 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=17827494438807481055729138015261387062467451031363692856661418967921946991913539459419476879782539152035835180475944980639884806133669736843330948952255822409062855609136202310329642789645270178092207833802157355619608627143893477501514303841589368812156662731248235948164782137363962914814038545629357736555046312214883725841464474810972089319027268383920489803948828295449976357129373479092078504187528706130582166411238986592565093557230005021506843267731088771015979085040821790978769216733168668476831454921311541067266116084611655368033574963760505414164753243318271913899926512077725211809268794829355069631255007031021317214737238955370775836337392104886065597927963466259519007985664182559029316920537258036791218983275068383135930411405939300787906110135963567535792767412031726525370152117532219457645869763773758273188569385460587214354692595231844438778140954020429512462123051263808274973181201881262735534028917349588931141370981836759564852561643538708361309149856447544027590734979159117761356215411984968512967986992136000216156299216149193276822308248733590658368518998534117037744511207175502828786103239036734265143098014723612291072653426186131474608255004735727514975657594100774046043861687396447803626296565419138673935708040751491872697931009019405926353908508947264079539057054492293642076847365035887505184753019805421183564058018149681102831291662468917172601246207162685789939887559849227706946946047115115367649833259221045971895791920784386838798919209185204569887109093305023568403792141164097504578361320880840900277212887407306280886230535020931097592991833541186938887457081218939190561160869197571223838721918041198471378983988039684874784790740788395367033748267494032154135282127724666613098015056104491817058034483958141326328967) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece16 : AllMasks (middle 65536 3 region) 10 8 2048 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=1168342675541687078460487552031408600810278012988280676992204071301543004113348353828354059116160570851684927591703189442995593702747980060231322446278586239627478773095657264073804381851481978973560501588690976719324997294613105919489681311822334632960973932609995656061837906746871436007254535319797838469386363188477707836717757787811841448102924982354808615872113331110949968486662814048571716021529811189792400993436316043439704546259153103217597465432440539465038043314439386563561797809772168908686194640612744542406697195310698738388085609589804920307041991868856949949099617468130546146593676517248123601700633409393999868388583294081253153177989369150814428377687189224939729014417517503204900746392673931251642026033125759871222881717960553571599299870500851121810817092996658810226118941935678226290603130249226549238478592055555762611098105374217152582055748130287827606475323692108943368318618519544023483954370696465480538539899472733566974666762603932936878183388273777781966434027441356077007807848707894790718095478823323812149229744477638369844714936335406032975640252714672515380328218271277034361155440118694414501962179197770718337896212518729622083521902831324264451439224673362755121883393077386267533492400571289070857450674176212619283900890837763979207204963584708801559051121838446636466066072004017670567388007327481414558475090775361490180229571588285846298454010221812354915550727051123625561754718359745852289736910156009869372901156425777845316450490518960492068630996531026022528550900590188603567411442474448538530796296319691459345112545289776731900819102712931643170644096722154057895137160470061171890040742089448411719432141765993188602561962440042004752545976577348527011114274957163960234452670044539380691125520256019116356430595211) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece17 : AllMasks (middle 65536 3 region) 9 7 3072 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=52078690967624280070508920997726280396792001983452282759841414312691580310146337824918732444142481571839119988804724081221599310559706228063651198175620930373919899310519899879557067013301650845874821302291782334036796079796111188323357256268289491654772636741264453582806361998766734399787352556886178605663375917602676949959036176814349956643574618359032062135672955666793905028942044361615681518699392910316683265110215018124193659745305662003841632564281520190779566167725044431718709836586381678875085539787101876641695476091963021693170933705966294705187671589944934051023929353032387743069053420273537746464458889342954367804818626836646727572691209471088172929885867826706013521561686570866567005650219296969515018489726878556916693540146904741990731387634598305931983912996414218077401552662577815203220992669922574018119729231174029758301112529333180478951051877824891821288174618539425190500983419366836371477885803110758978946573899640720992474283774832748718722869023055718204142902322749366179804585951237128449988086410704855939595475284046531735815053940014201993848563028989266350395334931826136445513636163376434879898009923015546076664345908176007784190049369191840370831151364772772406557433587438222719671830353278435717785763490119210246562151042551604687384500922303056211180916821235104739851412327612108707781793099808790720471008872337759290226347692324985490601556487848124456522252223496) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece18 : AllMasks (middle 65536 3 region) 8 6 3584 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=11518526493147070693138611502867131742561845037086088705150190902455618668983607210307157207231862283635790307192477779064954392157363477575248237378071492111434100838364554666562512924357130454532284524890124387426019500673095006713767484998314297360886472378359703208815984991805463174740751594789518989610332399666982244877164044866805225144924669854427803335244614768994188358962959307828076333268209499545323314716695329033672568809150003356308114339229093228678457735600353525644306881748264739698876623695786525325109958750836737006133110369094312003871808405337641405480166998403335404397486171920869924530792624070487311339179483712426838459615970455875159165142036957020494501730736157108997454631558970485566163645951532465084325378700754465089315830023749538100940420886238829584550702623359100329655672627417595134673454711010718767898325436897293588636489785195738217087195876485010533343120360660791495391858820182125620115529351135011985540699686530726137939179459760517839161066141473060080473142059111737894586154787240957368308035351465942688883666999967006984472107017656276812677) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece19 : AllMasks (middle 65536 3 region) 7 5 3840 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=62908445906234180379026415284306734510476781029154048055179372024463416361649394314740034855263767786001863857462717583683493594954200289273444790215705680218284759112002731603969549218136045163104980509922064953670294112673412963160966332541920880064246675357989827563760777758810406612023320617530111440438534921073890372996607129360990962691130537585980372454429186843105717936974362342564360355124081026698668380868803539982514060135702577874607537679561836671739653401009813157127271448956239869951208955877919503516500209612622452594681717868294969328113098710039078536456354365998929968455250630395918404122617403120609999293905364164515903444907773851724355960820447824714404429014575214886566796497614666969638134925501671578868927676462651418616187964462451067547214007095376487669259246045244062305909734072582914) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece20 : AllMasks (middle 65536 3 region) 7 4 3968 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=14353877657165248487469049936401348759812572016650970620814047984823731625835433156815503548028556927811981233347562017771812560069516780290746813418822677640602129342794221161319445266231327134893510812063282006597065937720716017725293404735810844422849978365182591754781088886333496022496995969787213039430550336576841863405368414736690347996501972161915587329213843167953365439657178941869052137036294119492756463901052764308996474801653476525538511974712547170804123262755997404438767814744274249148883518996891191267207639772046158319212239438581654394338145542579267383823285179572153366056216363178509119237264991840566941130775230729589731215970308030083527239133636527113914659702096679000554476800432169194006487527421128692082406781781616348138639635285202229123627522673983781173588408388720688988655561278728908024042999251621464343577387626060703413922170023027151485171609423007740125602401512485366446736567123150687919434760551033356034712293187699252274221432579455890775343696350813498734173028005768788113024079759696593474884112365293391786673043606910250837617033641471646525252297324058526084139451572348229417416784511855275731984465823313170112513347302171903475198080439737022526398971621368827308415385459515780495075444347655090075528183393686816189232971577057517100472402415027837093655115244553739568275601550459570218069128838104405377728579485) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece21 : AllMasks (middle 65536 3 region) 10 8 4096 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=1140959644083678787559190429975277801633029272348159396891756369545269673861596460286161962040072229823051011862127494635815184662524030877327203224517109967580231256294093997567635401306835858435873078741343039115602472786230868142922979040445246785400285479397009894029209882764057884111110941870465522575733248068093779840594628075096550900490539498837031806483183106886912787811345991089850897338581594424113807859172135600796351075293679864997286726104938377406166506721955621129454514798110682771986557135652048436960857620162119678043729950266155490976345224641066057842797651245868825420255041941005548080576564843169242982467748762743133464104184293192213599777083915886161559641542374550968432985688868551876633520420184982103671887526170382449849351686129359643393764864951218842203334819096329554397761429255573247899740250801901188840830560565140888948586686873925719988584761923346942562363816172012405674166317491953923249178115263465556497497452446514383601806193912988285673244689496768790811789637228965825798009750146067635665953228627284587398133151631116325340362194079202515789089377482608454078308569780615130274841662992158510757856600174469505799877938095761407537683175894515665345436819832784968247698167237958831327535604630448256642751595552161292526207813203184892967189102222980407021005539598944272498593514090341935628961320617174524460586036633882601532770955338684228777679848871656561942488485682528090686470022513611887563683791540270092833202418769999002149368577673949696831255587679109663882340077887088513966464860066082204845584822888828994932735574612930857736320624322874924736249945354214107790338915727089928838797830834965028944721166295112335106531891710176409937826778761558662592131545250998511940097356089373021428712589) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece22 : AllMasks (middle 65536 3 region) 9 7 5120 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=4553604742907447213275945836594002196366036090817408842520920693963307262613161771636182818819850045554026846243329999395543062736546801248695067371096081451247229628163469841569427860222943914121519996059080909567361492406562764018207868290271055269131347342178694683617814445705015873510565596076673438773157581318301340246019624628956966554312036111104708340234194542416858772862977168796122152346970313832696815772848055312810185438702674530924794890894949483060673287853996262684143341302972579847360920115531142858549507751767247105723497702064823011949473139256137349301376682512836965761027952895272715599843264367000024954776965879061496784502291341464648704189339540459430865605293618858938517399733553978965956741805190023038130808874880340619982849613105310466613938624320945552642993105247576827628966007262117147975799226684668894522732447020006521088302623012948435177214224185860195992604548877654229511776163873792404773676809613225230150583712882658216285555783708163397008587569591016582612648393996742738632534362577874418831833491711066226031269044599747496278494523949802475251130270359492249122297988785522818701666647804382975991395697043853652581884162017993359082019859483725296963595331706362225796493574346313706436645191297163543168912624728007496898123927379530224820115226863396996678354617351355163990700362656867864732730080597352712980957107979344971621982334380169191592598151206601744) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece23 : AllMasks (middle 65536 3 region) 8 6 5632 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=23037052986294141386201763114441546900454118773700470776362646522541524670270535057603262154755135223599337135231739613548990831647490353215666789997069648949784232495616943771782243756953986910955866080182446443586377774676436145236177074084116020909811027494949956954339622405237763338589381519672907621040671189364210912318883850884431810408424127255210185654404671525032930550741604348756548891220557592612448739304522284889966553360804290760984820846243948293537414107912614417103111893159357854401908097466790049318971655786914276649135565892654904799293960610283725002138587518189103518342656415963077334448840518374789761353009739671495653137169218067991372133337493672494447008621389599330115896369076501362589143962355879135954238136007139203272821807796933439143074935965188838933034987068230346884979236231680273892130120923633406803781921872446116077697913817445171418984370832901796277871421793885904139091969848028473766934234594233162354359360852242281059472238768911557831249799346629292901646019107492448975075786117820866894399458690735280725312982653847356115153811206644683703172) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece24 : AllMasks (middle 65536 3 region) 7 5 5888 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=3714630432457446196137042615698889678357234573497213207976210131368935529232095198199865509521689159165522248226983197183605923649596865187093121867591484218978552487773621101270253034179269668374206466027296827407312296481541217328470939886013427985496507078889808513604564419811358241057878814779552538083059252876037306381887700028796443773416740904806745033058763784615527166596189713425418782490187127313045025114453048467096719582634955171526800282102017851102238940851143358928771067788414350788546272405396802773228794318601890341917340701603173988860445815022846052592823106041533372622629459837190363218593997765778243333860497043722820444649108554817350811900011103220128565031440427954447613604982103689943002708539552845566070150121647605687221426887554372038895859150212309882831594841314327264088553635187983106) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece25 : AllMasks (middle 65536 3 region) 7 4 6016 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=14353877657165248487384093167627460387715031465700466919039387310322968891310376889199551382418564519143683818329824831536326166728999723750257325260199404919621607576133111441709997841153892249039341950833108740594413875746949802980733035761209636827411562642932616226671172049931640203879537927123816080413810558867294191730059528029804312717723855113674308472469053083000964673505100472538324382328645442360122267720011973114081554014244727050416600511207154197404754782545772119966057425916517195366456600860489835408376826627095898190682638196305624445125576560574450681173418885687825712797405618920050941236117314677195370224221924159683810965895492722346466406923900803591560476589947167696328609932260970071543333963008165314800133856140321987673411612137206601221267256352340763470436421548713344116559264743874171048020957000770926781691736317752703201442303320764222358663568421775389775722840711752838323199314784463818546774299807575955601221923079616924498637594516096148099653879348714558749336480078900829582060994071475690967361600664492947219416883536690494679112806207463282754613444614172905306631987241924050927500019706152556801154308758057179512546040136347530178250852447862809513134448901138917637861679684103261661227049323551598843579776582784200267188767545243980050972718483450590744258758009174611086360445347695897101910882332214534384488744861) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece26 : AllMasks (middle 65536 3 region) 9 7 6144 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=57154031115335616765911097062246862069610313819513489591334640051777295264363324008237190281026635041531159331456427402109918656663932684198204202248768624881435057884885595217013820692467092412016589184711195777661136474987141508792567638336881233626377573788642158174946524773907567734813148955032682341338772524801407043344748564596232868518441723408405275593738998915355395405769387063013713587782629707821267021367318530257909365700645608618881013861368502726211194866189096347130157070479675536530885144777384501187167349769508742573942572126735623724466034701052617058953997265218212373118946258049398740675927703318794358672912737885741374232480303575341515590685780414440198161183430761235174378246337003131639753409420980713251347492542359395662813339568604811358221074478616462751504787569367731292135574146217233847293037370004647542134450076967588356216581657025690155294004127173863461717009589256865061143398179182573361652427258228145788930103189354584677424507479808054318627160553836658120378243554872829640070349446430272005294036271072292181696101381471303647763854577678292228903249742483615255153793408336530732209985637150922660377129513448183532222840717442409765739240462133638912475095585353046310893632269764517497271000507694166795967595966475750022645982212462831143091081850250868210818013873173960481200020498759574279009148280464980428531857908161247603458279251474663866628926800904) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece27 : AllMasks (middle 65536 3 region) 8 6 6656 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=11518526493139311295999081799922892969396675598144880157956787932464518974922802665305271931484359182230904997168860102525791814496958193595658099642640928348738096393427777730714687915252666606169007521493003165125749047367433828147313198684471552632766975893599344862740850705466491416831245311579297681897990100530056600860431225199334469917919289801510224955207835852076911113560577336262895599960667571511589408697629913723264826871019476859234024834583848629617470778428180083994838803793161288527857791167501349523349027469594112115161964858455940662817612191466731904413208550010186641850981080134923165877005071082146373741380032155951072455214138684383006558859686211504121291711205147377609308881514469172458268296347558148501611056088282847177381451857131511982149478213715230586528321163598163941738881080569710768222105552937139494406398107255744131156581955979317421006545704557805467095368905366195946208017168531087423983893089147614823487036316571210387872323445656893126927141300128535111261139992225216027324004227399989236148624870007342867785795272296035025161277207246921728901) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece28 : AllMasks (middle 65536 3 region) 7 5 6912 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=17024046339834726815018055762680278666861314252022882731696905555535584525495873828157168667049068428608987295031367965899172833889220781114236488236461165106837853258600660486111995382435298205483172656650478794292882705087645290876157308266821184093196389696673634082336918289575263170660045090848402301795958254328435956960010355948066687809384085911977627656018119396738593166648820815763685023318362369715043036114597371469109709695886957674153568026016166653095702521231144718504701713064878757923088249757234677886821127127919218014938197908870539408663889266332472797501655316201502337200007662450213962153504039463322746367734528775395212347826334408591446350817353653971813470439351931894729520848040723053529430450651572062496704304253941738210612423264351618148518058065413864114710486906920149345574691231957762) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece29 : AllMasks (middle 65536 3 region) 7 4 7040 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=14353877657153755997826376086078490034282211706429315904493842732740939764126645295744061703136401893061167163313508172179786939866515868204923169840857428285605860443859039907599224602392459274331195125597666663636401468647955613296626841887108853106455668755571733138394583360169046770737638640281280736617695439139486749022657692219499603318076560652122704574226898048496342775099687621853211118603119047241056962316358896244577432502629020248746662461916106165063955824895141097917492561787497158669055329325949351177755985872033429323443966755994468782159602026292390036002029986632069517387220424518769660929672300793193252248073804559555862164050636127256517214003405060397836456872790854231149826253095593984981591476586161519689275851519761028098132631517167464921523504838822344579923070525444805864071347808786497283885596136028812318530977555208244302923735503044745335558546730726077355129096953531026362632053343325660053077755756902786595187209502303497641727253271242346394194958101644529712687911860757483641583632937444153434854094220109459822257419755405005090652051621270367308032174297415967266335896337338034101358723262431579069785924375215998898235527269681171857576249466883823178516469427008600361338509117341469717167342752751181596244246713299534465493743851863291902999347169193168612378366816893040789170200693828671181733746252230974286193428381) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece30 : AllMasks (middle 65536 3 region) 8 6 7168 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=11518356551166636044052054527178338773940589435320532832246134265131130529582147469466444291807812488350938702246923283418414416089154650916882930353043772455849040836026729084633900382796778467259257598667838020278256212459656117573075445077322908065685176272757125853788874455225286240618849200172978096420382821214364489468032906859508482560036446586451428787615949525978176346785202876327089457437413049588376629839276488425209433684473594805284448549623141825596318020422291454814840938491544208401583813152036587112731266298661409659890868590937766569953354735140210320466876856642205680467899754277460350467409635084932191700229792570268776296993130489948118603494199302888780861751062375333347281522722528170407567946183983509077826097771168811290892050728826309691939322753124309823249804096770942005514958264994639260591410479642865750314433400769089071692805590712292833630163854738483013192312398804529339334971421232321376875085999956725026389113956508567169670026309352463323220151633736921245664198903526165925184228013608630953887491734314813422712067374343915434735762242716038267781) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece31 : AllMasks (middle 65536 3 region) 7 5 7424 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=68096185359338907260072206422331055434147135622976094258909095824118209172185312246920529727786396532248220628672340778162047658878200916971655048022660139087555609620968975883139280088104671017163104723576986581342875094626179732143366753798408567312285000439339551968341920121019425095633674005629608987326780816940719190025353397576100711957715765144862822196611555311390778017533846814491441491329196671240365510396040643532503667431127628331340363006604649453262334121323442484942802942278211890509938645881607933613703409315352710028158939398288699674669166297568168037214517551046592851389174328126708192427079443308240542843445381800177429312280987733051820089828156261703890839026515598076816866892669797198156913786547663970229355170340352845680966610813978942960694840555145091432853428458099943886575155683721986) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece32 : AllMasks (middle 65536 3 region) 7 4 7552 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=14353689352355450329250960785446392257373795448157967262874659863107937166288153104524785629511625783094316235105904780970022466439460320605726933342973334712938288194081396651562178207966983572340942964546472857647573238656288208601456217966166881210162967584120040773684140924124154153669441249297353879343243327460473468086098642104478266975710572946387507968907001331352687549330855537152120546977771813586913895891460581054377759033052663201972466884613400082057926518764112451606925046530948563228953052908632686893236948070850902841053281851765048230500789872129955576324816752346654185945688408941932725960751994381307034322957378731254416411177696842882781692037797794995151079978700358322615405588999457646767245016957537310670012891430754211374108181963937371788245722809193909823468623073445630864870163708670952322818457070550610572805621394856708305439809448958750218548254298365058947488910615631129184754109242063805336459817058307702781021849720014885739745109354864776646582952372598167136034519877172806567132159917470309513256793143700134558447623533265838797404784573296538122267911713462130689850529527871691663543034700090176588845874844688791707113508576121422467026998488843457030575079897190135824384556548423253613345630289679539892329138491289203890755075651802028719820945709380078067062693484872022159305349614852358757794854028356173439432591261) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece33 : AllMasks (middle 65536 3 region) 7 5 7680 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=68096185359338903840340759090597569935712479847288909472895049067807986239738347639528883350066411804751738129194969722937464505836615268083400418833304800517594368689703484184610114264651145993835100977364767882914721509402757045349095778945420156161231563118536851114426741304259902024009582671072088714951312956454482383985552444398788951344383590517965145844167996482544864755784959878606747634524413423154227352284343973247448653927924152973007770807086636756490902589991425530435519103303338414802242569565620270310600626390168868407336133255477264929391802348390731044969925680105429762662011230705352800479272972982054395380544755825416705229991255706569777374303711481699983629577664567577897005137535272970163021948065589238685067352917445082450578952761318435050276881914663573639195453130494250163050787915367170) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece34 : AllMasks (middle 65536 3 region) 7 4 7808 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=20722648687461538296997031494595731241533622343974351859853430319016924948378403730229842559700477635458003740842899225378550217546438958952229185844379823944303922929150175418425562093091732872368938745175765630346642241599729412162596748243843952031357723796316640372436457093969435577027550309624850548164623267502896789638238351044294516827922769662109329003222918635060466635764655293978957314796344765265156787753801326397289506306807205702374848668364970661410673324407229994072674065733977228100951223111550627505751090138029576549811255180395958302445026209234273768555866551081627606313575785478131162013711871492182324768571461251138198743425342538792272608984343801860069733836794971195424266431377629880308625059701664700668939249438855772718306285236181923268778549586082533798513317656238653593537112742051181718658800573027410681592036864667649886991220518987724802822318685800746935812306473058591043238867624180769424506909755690184892468882715430069467286873651188573878647902775619112204344944158772959394310177306486281823018923554282484387462287934735189861227663571447001195456258107421988679434657202238839366040727608259247577642704389732919142036939536297386401215452677910622952968827015690338791469535117564760397952004077844537456949523735868698674803923624661496169587991158276299825931736717213478434025861296810797495835633767605859661866010525) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece35 : AllMasks (middle 65536 3 region) 7 4 7936 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=20722460358947077445898693375907156611293823488882487984068003447977088240531540691595608729792254491679513449878592287691981593677793779657506706013301848184595938694209137891806608410048267422967610772422748855480533671671773200448351310887253257910221041641347819164468599746926941539140492168028653605331929949560039837368776823774140066713425854599077980312937006221704900062994351487104103451561431941711648441378119953555084599265824036479384002463337822866851198165791081239036780141237538242521772033518168235841663744394846734710465269786080674044067803135606847683992922861513223950412829927853446286634378610727393519787033644756813542827005949548193039367152859275164636749958301045684034218527982569599333207354231174813757533624395778457522152780808780939446300633735897154113181846611817980592654501870494005379999899800515575299627843641724156296744294007840226739110628280237668692040176906362324904019705077294451627010536581252010282462669523453611508488686441512471267259028482387991056230239253428054772149725784704538392870647893151869573809347725710242104127177464697180286265984850569356093196022328528568289633428123438591573028944495119597107824457037046428318147584569997403822779637025545602047698760690137345042533516752980743560020342457176306347294615434961506649098104225567395078554694740045324133942955858042721465465751395626075125914208157) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece36 : AllMasks (middle 65536 3 region) 7 3 8064 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=91034633983123784404827119341298826820149562571173472635678459069006048280885395048243387330157956538877983261682317390673817776612073993365083247201415957780821804566524389956205100467915327650150389024349058212356623316718386002423885654049809016530571361159634270394154386297894337211699844758556014680412254193055670111262802978627219945085871936784365057513196525460882779262039058758637889919543250484588023574526721050362275105859516407257273561591231356035854086344390847084459921013311066615082853702899718812121264775843810360820402359378949307073046012490613744887033749662190051479529904514964784543010326897575022615784847722997653338158453359620310733989488046596641401321918140621768018469581846348605074841241956210166898727900185481242817935232311780308010438401759228475160379724494535133179552896604331191247452493903421346134666147709185009268699250010005523176156577801358965947537420456176099517632270382590575721481378200586154104103899995812062473685593321132822349319626843769662707317154212533206570699996905189676747031099085556852805437785840902018124854512856193055603731037650443574802878848788746460071942880830709038914398819957554295625495885391696965550393679399962952460121254392088912316026280134975858367666768586737812560907685905769252823868585959582244794734704643249828165108710083269164705824768193762404014466115413003518281069736020767086074103393775597672014353034437968398892) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece37 : AllMasks (middle 65536 3 region) 10 8 8192 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=69638650151591722873257643336002854936379595801422033787866975505067341878139756875696361665803332476693285294300026718994382257569315870763846622104742617762870299089675416397945717165697687939135326084532807465334937486005564159829281344597524868185930193361427920613450103274524755711974538669538201962593782679355868808091445315606960327243736639141676866463863045821105183673327912459452031703638969429188940333881916228612363456522905950863954483955707471060342458076901750412393603621884356169453178407467343763933781118200544386583198409954784939548773702674184900435470715678209098479864599708105616024417456918741943711238584826289004075135393473089721070374497154972483198309959707457601726165935717228199411453141199314005876221647263816321580235075312811210525126502218458558576510009053847291583002209017563857379397426596096063256507168627859720305344002286967530164640328429041052891359147095573671155348384456781862900723333313869867809766751407097440761476255203648011423990075253778851987057000286609175734799983246782169356410314218679574862536431229784618795316306515263131807687169027430204604951375069898622318406711583513533558081876079578482554782476970132353408109506811137676896242516614845092530265858147315550916244590076940418892162771139019152384296278031871088205609702370355727348988563694643194754905607841553298115285177984481097680848634403967725431594450930879488209343031654231158930003353580504643587775778228715990405370919499472991737755780465152923333853091673218500224857753630854464760569679920766011639621011481761850247601095331659893862459338529171511694844620156724558204038362567577893011049984255166167207591552534131977090522966301566850701534844597164608254280421429260868843139151022870339373579477007756195660936) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece38 : AllMasks (middle 65536 3 region) 9 7 9216 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=375777054120007203306001217595907338501184930835064496364215452904996606568292907154463170050524708194427458025027714024912069061410255452865951987702902824385316354186785432526772943000335193043651483723689961419166353474524030180605950675358473334456715008089024943944891309729997665604539836671855724301134621450074924846265566751160008948294344672225067462867568473616900112983751516279283549527436696189543992890582729787156391532019289330770324949745020331114645530254130689200698284118242660481663752352619701426973267642332173506284056423619051070380444625778118691891451369130380334661217458637473993653228621387019322459952215606661249490321507198854773418540176721824187599601069506895014296314546205602671933953025285895530521924891628454398777860803384156980059136920791886219731378538844853083681379388623463847364709415775449959163599517969707355131920914756790184793510585613985668585806019269604047203584167786978714367313871397036518479919242531533178609556117039025389964446558571525698121024012298833872755023811821393635295245323760642936742190630173522431172503831616611241998805202501715192332811213857566878694693022546651714752862134839607458271575318751625430615852774622591928558523324268000348322304328521726673575104713269074736920007724913548269190706234246238779322074203322691938813957229261177373312234245018725303548640643869355653759981109539832576538210388438155474105317728630010496963876111730931922304414070221761225098400) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece39 : AllMasks (middle 65536 3 region) 8 6 9728 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=21824055664836550149353298490987172764364496460600102373935349912041029718834003390562800744304907721009410893120200818138453354010321492395077001765721548215686394639060186287914540234016045738529144618644931674756905572980258922925315527134742984728129197858107197915201056772538165683086138735702048921834861834330626430228107465657157950468825788277349456767179084377187812316942730892909552247029265234864154763970539905999801946210431976563447258642961945339798442716798772250146029609547893868549427206239845692020394413338876253467542985184789342692988796462034732149937330823145052941716940806783331485922097492240796729107162203499209879788211971385766039727114934528545236179882830714203261940378752409076923104527464816580770883938261608084709930019906211077319171745804737916456891916933502571425948859353938354714707571080042495365149981513943135256808602831748724016435837030196675012309768544572795490019878680543265496485860265408891995174840417383073752146976999507467948551448454975943594057571708077083627808442165602841779262647473203720783494290490730544316664482588026553435013) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece40 : AllMasks (middle 65536 3 region) 7 5 9984 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=19698331272361956361442415973862755826175905190106753545387706046622970366556604507361679219303450118675624415769244370806076205879435580770516122201800873113381594929014333948726190868564826822635969579924165925206692790453554686242174517493398958262458276004769802927383896130382294364583388770123337422039026526809599554031589109676489025764458996536553844805076279474300647712592460058701032766031270876136979353528945629229020746234824324742577504729419985277647133778962678135876402701677700655847493663527650588790809804181365087307921243740389657624161824503710382323546076161567026887089540317803950632983858246252922188433500641690771035074100758539738151342806028967109967722285011623462435749981389492038535238574564368447602488899740080512842054579880073895368749348590304813161341950509461936952767931655324418) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece41 : AllMasks (middle 65536 3 region) 7 4 10112 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=14353877657165248487385441604158312843394634475624129474030518672169367910171380817589399493805194106254078526789675008529156989643219502364226075456182212930077933130047857631865640241193960039105815016886570200472322557577656703982501876737644532345189751101242334424565614100308980330803504099537509871840780581320314307792094686391282469201504260061070983174345578208551522031503112770140026441733438156760712573430010184638545963153108869572973533535922787305028129886439111765366369405576685846887244048475085836856768277605024105363292584857030481826347248084339931159005052813866542381218115764289323897852281340450694066737823324666943444069181713950288237266866472474263900077214668775976643208751249383078503556450384926640424042832376497584687585983477419044908590382268347415653463406626328545660213493930858018665239816919119196160289038901877126577786533113988049268268497835425442766145753963574973655675462833979986089708875310074647291471190448166135990561926824194437907786257477697307103652139178408669572947356528369933706072313291771873225458545922125357106122401887493546402242665859338454212566240850385247346325099523138237291514738466667855970381250465635732065685372030661111633856084750013110544479958091197683569875341774475960375661168735637053486743085380197143877123725064405865976445543983072592969456277915490765622595030090603045826496235421) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece42 : AllMasks (middle 65536 3 region) 9 7 10240 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=32910988054179360481327736123013075920992812582785499409705613052348408530855449138200360703773061447345653954918825122248115974497559190727341493728529929248734569425209002423655730664649302939633990478769495675517846658758271301176281334487062075762357618186721940199818812754268001756082060397148761074473466579489798392705197388595296157175361142121203376218259984572143277166448860668504469443435171684288107330693399905253933644064001087325233269909551167333968214594326743751837560739817811701118727037966444790464938929930167367466188530130427495501121031873544126938261360223319954363354098146703384247189601079806814670947206578393640991331906566619452560136843930195569329766035302938485622405936696492189283058780689457954850663960391871481367176265502299570835037075492149001345802632278354974358936806386142080149200515850404730567415058115507981935804722777618732007375834443367362567482905138640608598411432416222412475447066204366739199837797720271435538293794782171571559952972265656808621836456132862003726453811152964680946969912696916564859447507741497615632768961129851972635614765929142238622440958380546230695371251420362879192592311698484779287336047844421908284335113765948280059554247321476765980569267052986615412116439204998601792307383933140854618310788535288098943770680419304190026350167565163176442680779114495676072534852873523553997464466017792623393683655568601277132979198690312) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece43 : AllMasks (middle 65536 3 region) 8 6 10752 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=21824055664836550149353298490987104133993169244880692616013724891963308744240456350046796985151076544367872082046724075512073898283350184644580969495079657735926235238872135515616050247572615053368037189423068275676711586780857641733878371492598401738302710332916630631171212694364941533221974663104209262340453076532330866746348364582150693977667923948839793534753672076319364817952577050854386778618359754414375482417082634411401918177362729037036607537908958475577002232446988576349153369947388916119286460937249295127232078094821845198540629491455154280678532349800209649500320820293796966597537586323145028365640984109902719465871000734632343826986622154149674041312067166243395574038995122607686433836165336986962715785915710013742853760595023937730331640186065536990036561013002237649949093809507365993906536401241057503899001871517656504285123305424481200002224991479984638082410146409634597998660476774219781676342727439884890676315439731260597455075319790053219862670414650525082966237393946582978305617197781100165222809098259904049277274747555505743364403909546277734215336445287498711941) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece44 : AllMasks (middle 65536 3 region) 7 5 11008 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=19698331272361956361442415973862693880595738487768738312722477695123309959155126384528280327138034332427969383565420808763421605327608150387161514023621967103017450643872092511030314697714533472485561211398115459718076318594519546438404801394065260458671547099097332703692760646078339808269186835026304850907247362807060314711485866352884547331013106471455677335064343808154554714829778424599400006058265297846271679187585128527251776811226899190269301906145664101755062348363101682539809125489617795556292530857626409106528525530078807436275828018162038900355558782967092357509623772878615865935296293368858730359207870185028908459344017021330937641310310689645954587565285500715587748218090223931111908679853539721468610473032914505857639194752039595844587295686126824100971018277917106950242386160801609681728194338816770) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece45 : AllMasks (middle 65536 3 region) 7 4 11136 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=24228929889326574233162009505167516217435907224611319699535456316497369918710314713885279310225562294877144658405887192357476760412798816336194433691684000768387755962314106695214895565694376382203043155585340653746593658460614823790000820799777189946507315476996471527675908340894764661610597685455048505207920669686654418795244732118188497115203164693971046498288403865647664080192451546768380570533260883527797479392369989468286152126972879387625876906686611665613373280630846238712069480396102197010840028355939969062139285102817163169988587975798251634439704874973189944089383891604812667533476133879778954974920383688449685386487355624658845742790716833280810018194309852281703499907353851141519657964581834593692005280116709958515248569075801408303210959310612566296139914880205513890630162120617841883799860459205025805682264589223606966337176262203415490937071753852501656618726414566987965152765572153483286526981315280456411331808299057924584994585974815681818730200457596214873537018019046129209832541826288408948940285995187722116589250634339390384697953478077836603698011268827090948965552249199611660793019549091343965437650281402538991791228543764040124679039229901124199372490344952347782690977488815386095028476381423099825733768126861321288652959433407774331952046631426907838463891511306069488761438802077325125070051609762502568801421641360685859231172509) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece46 : AllMasks (middle 65536 3 region) 8 6 11264 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=21824055664836550149353298639558344515912578387933136084066092430311728647163459455937399033675809283824480254014964045578190614426268399964237330130192497661052278042647728497500560089260831475186668917729156942012941118572843397949104676619295115078795489455094717978262353466989362143851448236059901262818101709375357454452653361353388754640042622613119108271043376088574147342495115654370178580643495409397741665612697820900299492454365331981178613779015718342056661748581297782437144645267063496883261374281306507610249461944947645104792848218384666846166688825982969861164097314433569649467446606166283256169388442451141116211286963918786102891580436827496547535967508477557069562759942313969621079673480236270971627581042503805413898649000995941700086359176075728784886573606002931454311612556358201273891015081296764699147818207543506638464541914100105746275193342223535387087669159018796182690724245294176552933570502737273146031357739284785774256873996384809609303496261557030323928169401321426021473124801996189286402168750979203076999282337878694459337115340679646968614093293304381899653) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece47 : AllMasks (middle 65536 3 region) 7 5 11520 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=19698331272361956361442407525567744431420080042105250328235803692682898099106421786407331052836601896112035699306669228294766712916120055547011592861611948604578960106617009518569536291728371707470799792437221048838626714017270220581956927452662427036196418817566327631575030881294565916619318255338397978336350013908515126550056961435239540460301568540915166115219064074716755096983014619979311663000199859294741482673641539279734614343398882839943509422246171376366765464423658116332983416322927084716042873061990885277364703860069429611680675013627665385523891635535193221517565655013652349341171471804441497110847072635400606925347183850269176782134548130735452588631076145305358487861854073323215502937425853107045496532425192620627098868121163795989672671968076209723618135045372106136719955866254611431924652064310018) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece48 : AllMasks (middle 65536 3 region) 7 4 11648 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=14353689352355450329122859315015431552468830093882051209358648479645940160667881021418582103711203228808429333371666843670115596361227232087314570696969923374371796469671403785801622953660549633778940093592007466469601301010919270020592237688155974222750854009820078447213074210630326385517781964673770539431972551767093700025473636156241252368061639211247977879490333107864139310282554975040550526854115399345754096037465291741813320203725487527521726872958841301708336610022166273943706914605016908998108632842460986541712405954909127016531632224520717474082183656125742360352006257513673835221063855258469065632992925920720363133660684826251431880125553343209730480162190734182777440157559643523878130835250390517105324724750288345532260991895667612296626356344358341147597032612178217408369387094724300918631732444755187046483215585315268085119515106067831884292878606241325633444970241078983932134078226543807738960745287435677834403670902300704794866288646085438229028773544836251237119092157655717899464137443631868344989573482025039058729568480556651739193153247261358118540176274976645724869842227627354297628385933066836222516668530542104977530812950695076256276193511669109600955302580882743332004586433499986375144308464384614738229401130169508601831520713414894113745893852961527328899052163221397951199471794075087710319610959300820400812152696562423998430775197) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece49 : AllMasks (middle 65536 3 region) 7 5 11776 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=19698331272361955506509541401436874472135599789933770398459346945716849815181157710064100303377010839049063663022390944046055659201515867508636922962163066077656850813385819198385261411565838839593962410746554997593528052882083942326611983053640328454193924513770181588647478364347942209194795439802394615153004534906036270901167997484613452533413192335558128634789272413276669160320358866624582675050189877552460921071449412767271682163813179343311419633489131465097271015748070965006630768930278648000840879769821852888843686032321934021909019038035209244027858896417678764795312757215574270484778720380191115414935359909596803332255451914931464660254046763296560925002194509387145805544883861420260059499715269674769918583118268570318020284805516132502458923348629402595194352465313828425410055618877874806795509815247618) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece50 : AllMasks (middle 65536 3 region) 7 4 11904 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=96915719557306294148957239372261560662199915404486246845617079503673426551687187209328703224118070545661849072516334904816108015285463847442210447594579279447795322676273383532301256791451683592049099863285004366176419385000387831794730329679994330659566588992373301417183619082664372707285079195355379222636038042110369372911047417120020321199066161356997371021699724931546468044211743515467874700084088578656958120628834022152986221826755831311211350087903058583354048863736978344166802545170853789257328264877618118647633227717286224056116139701355861330907692753472986474709401809116617351394852977681421850179183393340408477047414151670011844773334077570234295740906254089088811344254051466590892894670089392521757725729215991208716969528455489349202504667221674298894179368642029699538890787427975689648847902456888539795191545854614885384612072264336294001153853996001368267506431947470893763805113219103344652569020141997765251323275722792899864588070633316886068787164342511449178394460676341428277305411602316398556880227431711103935855370443506495794754141634838476824831137388095471743818019389213964289909818107552193830420166762585200821080876156869532248934716074601658516752823796484275011432193120157145952343769674887718634473686564096818324670974484477359093442437607314340663873233437319313699679821543784093146597063569706727084271306575073301144350427037) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece51 : AllMasks (middle 65536 3 region) 7 4 12032 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=15945836551933086026220264812942883621259614403426726361592898074769551467540827652670689344628134239354371305765844752250462117752208848591251916746538896441604624246851733324337396701586457022600147114552658255878264464442200718138411905652799995668236771367363146976643796915030553639189009999097559944298832664258887626295214849509083113202731467123728951111357042046579470840251030401196389798781373961653777083727942982694022117058016040882263323502733579726865650397728832278630492181524967574017452487234973891981335997736458561446896519178826871334752732907728237135810507845163852831151071002125204936415827557040999202264931709312077390472942658803142402019971285920196002936491935451834929494525414182899802712085224627467339512438513119849197000700293467435116258987838669027863979780727047491422975242445598112270490030377887886426375866523845862499450575351704991644644679980353805991100331186485762133688879723000861615805687374369857281398366604650577017744737374762440984788925337912345151114178074448918708819583939257127095975913145349468010533728530607627277376203519946399009354090101941141863386154335724606117057296305599045092218234544382490842789108290919819294346176056797553191614882689651560080177824394622778795522652085373139651513153140889984491649278629748155635541798354702417068812223753554024553185607208359948808590366520445568026530482077) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece52 : AllMasks (middle 65536 3 region) 7 3 12160 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=24278490159867628806819466334190341963998173835202972304106700948482222053140238279163380193397772201444532055962639298063670259361249675385863225875458164125168761681599974796201731753405552361383464070162807087642195246557506528623583817109367766089433413869385214297664718939797451167683399047997110923601919859444937401306429323690917854067103387802458799160259158195167759241168882516783413862351171387317543065914793814461529462078815822534831908371373510387665959192859217446694990687128956563219371634114532124172980371669337537570343666183188096306942337963906586557248897327980608637696367723250659997559298516018675584103745402809591394526776394426556858232201751681282295570802354824823024062467573124795501033713490262326760113531750346350264697663664223479032159949578242902086993327206249065665429148910792322429981662682870649327588343924806243183463537865836921144705951390065687592078559783209229017148636267583030996098284073582762571601044841595884369902876652128839894751449837361432712927485843898532099323862222444111370172603942821066328521772408903831311548716516967485190044162177734414219494735870045849875850583238118937543228319100291282191375927482731525846463236903136967219267594581304517503455411736986049864215589811861615678290736053749677984905186974586588684292310059656004104540295976572480750286446955390955269963261783070263285115652652) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece53 : AllMasks (middle 65536 3 region) 9 7 12288 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=65821976108358720962655472246026158519119913073717301307407066504059344185624083501949688279428737991207865570406007123434059606097555434671997489828599484874934481553912910328307317686109374865154456113013218350806413656174734485711188488957645671953095204241188798229081364011924254908879039912398895004992859192488622590413794478100272047050629023587776266041045103900256155237815836230433093430828025447138147439486783745687707592540410242877404552798102063316347706654578888950724354390741560960501592539275547578077554519834337082736075128956268223232301644261371817247429808871486507421443149111133401703153124753693579582906720810148296413557109660598278089909806550346511296364498330201511250250344804624714498590316460194431368431386594229745471527633287029562109933672273644460183667936498827283752357861327755473538256167269850079934352556777879337071218813414474603660192598427916218812659923100098337836542121706267393172925313360241003276552483089337470887548163831866121770376495570045878323884560218892438056412044152893593348344283040413330661719491728098375264914119199301203544939431365697389120394328428523132312131804779484790785896415079177653442494584567383702732623290350607490887148260589704945962377340843004243313738008520073355976638253262841612159186174890563093149620919564068848310139055617140237226172830814863989870555202343068261175903512182942219033221740030926758336564881982472) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece54 : AllMasks (middle 65536 3 region) 8 6 12800 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=21824055664836550149353298490987106347876115284097447769495067634546461033743473996515055170930232388776988132120118591630991376218592762974864261045862446016542307636008119562788918950905346342594461023081681380990352591367102475802944360328501704855912236268599739914515014250879358457416119334837032935374721472835718007021716971976849235919939081333955222434252021237113907192563784482191715030204767582031523688049426248108814548340292317419675780792463299848907673609416251181470240486204897146110019339718515122179976587743806123021514276068258926488064020956385598406281434355048434692283479020747872504942256672498839714690270224784848361756061770227486915041658880058191413038119369194649204041482087151480343826251641081247988115420808945049140729120528363140745745989196180341391816426035233895863585177520141560652609488484749513427010392166665380731693816130483330020441442365953113035562654466186524823205486317100260370617372075595551216705850776527001811033135594227013178474077440085932116211625143869829934425024956010534000262349302650047986897897353555200742065349405872693117829) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece55 : AllMasks (middle 65536 3 region) 7 5 13056 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=19698331272361956361442415973862695878840259994295771062163291512913621585200335356232583517207886454564990513636511891409958850506699357818882630215441571041912713770822809843569873200179296155647125067262514453694557718642324207498922498603537030220019018940150716763886314840167327338055326334978208449490859199120780014343385107955913366635295071395323747410592540030540456938792828282392531804343035197696925604930384275963736390372503644840230773298287603989603238805078340753294794477717158909279928062311130539704203255397047074079008483912952671508462261099049635670219164410974980185412857481098684523656227967250488441368655210775600138385392916659974187926696006543883391276076388833270123912146728071786265679121337444652437304717061392736393035339506157004111196551129759867168458781307961613926494819262333698) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece56 : AllMasks (middle 65536 3 region) 7 4 13184 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=22314601509428311091977026102231523487734422807542628371079494632175898651098277350497777293750204532916280129616954131974543145659254986789693745699509304760335000430015058301091707810002250589024602696857054154364790536507384160631474328606793403013353564296718648703336650163494443734073296955102360317670227405492763047544124071463432813373674674205902729131493295674031249845601907871156504475113672306673171827598435326852244057719557945848773576736086752960193159213566918747718440676135047152064856184585841528518695878059710824079617606420936732734267465267118724548484055895450684868240706554733296787542663251291335685717879042469931009501953241680760681900533599882036354212833894660997152287085316135497037908638386310549858107026494538132427176436612463403885002543880251847273062950261224916159563409618639859282866419229983197002411820919634156523372075982439654013169001036659684882948802769319871311243138663382234316196213217078839799768885719472127596682989743810922701750276595236877491791282477368414235940458293691369046020093977505470720500015694557778573467951505127176840423232571303126794434416278916658035226889366055414630197557787693384034587452004595452013106825504553647537060505095907409875995066580151129077947084044046183941273790434035097014115271623312680693662228754640297692684061984763176346251256781561974882837789646278461779120949149) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece57 : AllMasks (middle 65536 3 region) 8 6 13312 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=21824055664836550149353298639558275637440569661569959962236716999373036488956531016899735194611359214725644591625224071370827607739312981824985022441191741591308572011178024905525526241805276903305414799357783392997986973485041579653032300635043965628707895740081947075622764108380051490034379020564304741491576468362280062399781836472423876420102596398320876678831609102852073778268014093754299182077458446272237354193714703660199013865350729798000785801574239559588547309724911900035766460042947607027646084251519185311317760860754033747497401524559572847561262549432175338656484035678133242795663056606877442566719372543238529008770107437359278157825649811843675234966157645919895863905538433332177518656099723033286479482139380570913698267436163909811842207987667888599452283428233843777838934501976338667767037616724844657323588299027508515252570930427222357148467593306034525697255484132264363226018823472034753083046659346341214934702659809068631302397927927261966798816567557644074090463621929379724921560454029404439203945417820579635476365290191469673071814086164239304301734238714042975109) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece58 : AllMasks (middle 65536 3 region) 7 5 13568 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=19698331272361956361442407525567682485839913339767235095570575341184777083289014529304219213139297005025378420367598856558437345775276795710717063164573863310754296186654662543172436856665087057623069352476383453279544963959785940977450540339186659912247932747730153220224101016876786611750018449412074144798617296555252484180022710985471836066308963571079081287524431780732387224420294542036931826553148382591376878560462296763953292001625971243231395441194151290772942176880315660631368312162398696312813629879954705517343327014768798649207208673160831341319092995550147786405828340676212101857359128590128808415614690285983008370422790989466529252349769908865744896736984509442345717152391526969914726233465553435313868933119405056956325429660932017306623763293907460730488296496163452905170907978584068505387599714779906) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece59 : AllMasks (middle 65536 3 region) 7 4 13696 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=14353689352346853584965507951680620099584015824971228479603445473427362085799710111449321055370037028944150222427051633630350563475316777515450286768652552418019656615099688865852661031941778135769997781689102334719979874505283840748857026599384495705352659639277315752483128630315881860518147152040400633873280530084421245804323170903960642414818710836161902503897071260478089547229438943989184874314919150432521255598157752097716654756412501712954813184670243112326939668424375207468439068839028829941915340234265194312755355941736387394403011917123470646214998446745018741031882428369178683520546962178824080798001972752733914962356981239499399767048017933076698620752098168786703420746138694231233925719981430502965066325856577343848608094505185203143184859254680686283256341922890952474015152731809260588248015974530369831324959129060767423844633622277772613514093240205995683352140296500041368209735498285919494225157177821934909968066960225089583306433470714565806165880306630287820617900226578935407196634999865013163597580318233811181627883491444692818223039526340472026486426514728614228676180453645704832408633790464897695609965871117367187936773572240213785407888648190000287652096218820137500255365366437802842083661899064745521808074192266343598895065456283688072379363246944507222357503763091090530458551367266522175884043027518031716304176824087659480872847261) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece60 : AllMasks (middle 65536 3 region) 7 5 13824 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=19698331272361955506509541401436876470380121296460803147900160763505622049642295816038116440978752066062146544177476103151369382732859053972940847899820308771869223313945691263982761181444374925312550040242843779224281327244320104146899136532025993121353911952122901189814627325203997925244540946682815619791681200926792924409692310346095049949802136715319025995057897129333871385159676349639999763384149891641878160317534369375173946033837632799992294624120862337246527150967328938155854606619515552739353674637414723499847783331345522384948695952132584720652128169843076901669589216548762899081785514007090716019245888475835433181739065113671960099844365254163642399873588308545466609356312900920837757710559189992245488374756805225759328394091145430106979425386159855640291824503008136599110353372396096790891278776861442) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece61 : AllMasks (middle 65536 3 region) 7 4 13952 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=24228929889326573537239309843065314129005388647207262566610530092342668674937328452007175238890952549109105924949337696935330187661230812831259397700660480015150776270822701439391539293797051186290839539428767619129761462662424589878548694600090265011075719519046667135847582911134050337677152881824445423342596947875027231095211340410870535512332870689932154733648167266886144102862950063586463892802140030770282077873192623676804623841670485331057218781000958582539566457394485883294271130844871881836880678409679645882676506988866868481515731558071146115813330190754472661835575619231730287807100117627907550236790082903322455271707002108172740596278233736779319143206958590821965955459992613415152702778880030119744791277405015771923781253257709850415164150762388679843765111195035075153939642680031106081309175918228060254069522660488803930648010998989080700236922102090037612354374210254844621556720019920457735154078563822451869991200829721562818782567216122214454713676470374520144605765829740844818750282019850378196205259670346692277974668083649932508640266274701343646661151177591682031339105027299312558868028717771431036743222930098497620228684439212025465511017466007243868507330062127707635183347893579411516963275106133530505016840270034053736082010831348844052235338326887966998328574052756682248520276100646404057516151389310895684587620703316089137673471901) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece62 : AllMasks (middle 65536 3 region) 7 4 14080 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=15945836551927385027463284435152429710399158625096391288176289765382489627839536633243619092561478780837265335184508493496614587878551522767996352813415894810930543520450680624482252248761678759813591250198158851594490302847441708456949001220041589660017072438768226107423184201152613007908223717265342560151211409109558885658651690961692072802302241537121554458778080643066338040481778795710218024897298313426546548137262598247536130341386178155553157711281680628336287069279343696696660133816655998791057942797895930335471574409496403741077043391429367265676115978431775881439379895433770535130349029505620917411323355045685294929223136228789374335499616170298629503683272139685308127131162081055346832114986828135239705768230115628837962187106330783107753067325449884267408796115013581433890434183224465949682907801843508475860734909045183418248442913272672685903912630098643984026037417167931180824963020084347110169606384746338872079083656508555300738163631736958778205007577496046555324474419342358048972869917704655998974485121405968921651580379125564018611226918059190851122545088695553239753966264829488686753728617950327083120120774161113120694768867283441007910746528678399422735975359899433329233400250247012907313626515358997172734226823969884221610718702683259722034051362902421655984725701757750965484955489921580035072746257869366601006266169327647628583700381) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece63 : AllMasks (middle 65536 3 region) 7 3 14208 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=24278490159867628806819466334190266080776170797449405518974795547150557987769755578677171084634559492134666354265244442566446768709780689780009260349188933260531722021214228160628293562876337764370205189365098773005546991917743263528621222690929751310286097827992383607509532262752682332329863366103760017178396063510129627216814203447553927328029140867529913566224974745240762160323238414448297557920403316473524373371496007601153681569706320268744226142060084110675794715799265802575361729401005493793197332717827753208637050536740976660631706165044302416449390506909926756999533959458021130052608509598020520432262385528296437867924677185051212601000232401894364102516831433336166794570445318117191757887659278579681936239898310048516254845570497048937322305131802520118934190399246663690660562955903714607630208463373726960057322613882790859227314466692286960187541235594014346350467574885799120597159952302713586770507733679446466099556098514101208596642250062638801647194451344920158159118693607675731270574111106812775563640586434784151892370307924696467132454804872470585383106072102863556585270860970619645222445425481513108395392185291710889239616263812735880533091460172710364949538554714645990226657420322835521338527961181259957309075044768419465672762259454212429670379575996415539890619388618037991679610619323854324689412573153573161218986296174512710718720556) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece64 : AllMasks (middle 65536 3 region) 8 6 14336 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=21824055664836550149353289279574595012637690220888177257232510452051703117491651843167300218758484494984196841271945962949907466659019480427453557380626912377237836461276416690987929854182921260349777121787926525309157234635506199252632730852094799375740830382037465760538617353255456960385726446487281804470291179261379645731532260828029936892344115535830001511142225268815783810279810239352682471297308625655347887250332133034164946281379942138108190783482641219854648643225154579137821331042708055479035682514549357469238573194369704642161427212489559002628593850776058787574950904976509848899200892175715985904715869141507122954260215771817917413762872061856567224943701209382127787910145368414532003516132969799140464088150945274028069815270274915109428474297792517734278393266588184014124727561335910271134972750497352384995956832696126024756084274377378750088805261231393242342716637978886848845230580708207265464807071517031720079197776149449338209916855775653384902873439780979815727238677828457739118692189724083614568880559722066084489380311005065785386680425977745968485467611965393404805) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece65 : AllMasks (middle 65536 3 region) 7 5 14592 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=4924582818090489090360599769318183259166063723525936777770923681275092531870714002688152299276515377060675989008960856706628535653578352982938741439969131028711312347791501355220629063120493623129642851105481628496862092743523954858401442829515644237656289429830828443412124466973627325561525968151772944281895487943152488966819228975537618784305517503020763293184874165955046016573345054508887090206374701174616292623906598839255810595588060823385858320732451359124690073076555028500269479544567782980051838549356958913218887702401685156980180793887882469571236072053530886602478461160727232002209502020738778995389458308735193052490616115091271519249012757649960761930359081635408769066380698632714157345944058917101675788059571504602380082688273430542202145533239742310149819697545343982287494037692883419774736739271426) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece66 : AllMasks (middle 65536 3 region) 7 4 14720 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=14353306646186873853123391609513992385562717817622374983119172844884798558206844239564242839942545622233889595645601716769997054838594031863480645213826630417343427601429818000385096962472647639804046127366467606479543714286737770536543078407867829730329613622257486895592471629609323402769858709052492143177490862068220073112633254034699155996454988773577298555878573409172316192476097979722634808095653201980964172725703707137563220435437631520906281670928110220546584378343030628893260445890766603019785686071066160975578948568376424444868955225518346495445201264628678671660193549760333563943169709620728933176617360228731979204503432899222392192455802470754121985103879915213850853106481355566857456068867065258726485706319388812759461667001870248832369090353238772265666697057610139254981852278570548162855198995582915698172802957581630238752655023071765118905852577743897857280595107998653585934175362055847008660169112325226253397674551642388219500515333592101162836220272721818622416960258620913873285944430149206417489626098451108684664155616430301738086184235843017274103533378693015088951846104462120587291355017788025499246132871759320163735194367497531873943080947266305187315710858195886409367320404436372047828124549008053802763427582563192797312485163208445155081213684212934207694847692598330107078199820845796431442915776679544135189039617585995113480259485) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece67 : AllMasks (middle 65536 3 region) 7 5 14848 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=19698331272361955506509537244339361662055590950181943980930425857179131660898093955126036887476005114187064528472360033363962470755793041681057679396991390844210554184194497647818646469992802674815800111075362043467842563509492469292639194094192742476967856306012319711460014012915911078016819350595677853095130165171160240556148196992837647195737177043801278488433806696341700736615289987093924361670678495661805633490558147072822880040094849779919387154147139704533850723680470287772005954727837333362088198989346337279078833467212826996393584959485769474360411346704283204165787820916835268000215991733809580125097997865092770247831598132277311403092909414937896968378739221485226311403490319313602473048556167798298153736846209927380300070953887879533933291326812519798234597155666594433760404073646640678504694358934274) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece68 : AllMasks (middle 65536 3 region) 7 4 14976 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=20722648687461538296914776866856730666848445572622039752332721377416809591311057648460426092164475338151373027925493284083290623785416372049275513109099532061427694196111476291853536722980589346484371283836726906244629423191090985303888807332105253602437864251949144212367666820916750065719913715197928075736950771859427547951476752225983969174605174628223952837095005911374907752109039799727852236798966137675809953465559677354150424101519182978720208065366678241698211896677580412100853538783131066818247519464407503341198036802378729462732363979159569452177443417609388604250224725093066777962377723245216009030018436461711256272943026649410664233688953961891408441310813153082249561358250464383245859317750767509583539068967146289855407184469715474330755304170134590929706720451052941166045348747500491135014481006309027675263965462721209761804014304719981548140165847908412348261113510934894605246891353099273105081044051396891249363522904549273488559432524508348205772908852206269576229724255179008557030912476561337060056515389099253614977098638035878343237240231802900731907112716774125123960621292524118414598710859449526841977222049419024834999563858416295071793764680943843622113641196065814727122248307699790881619199323507085109831234280641561554738310994929112716188937915893670275942518395805523841840338954847919125582688180245435282808154287189263377303013277) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece69 : AllMasks (middle 65536 3 region) 7 4 15104 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=15945648223401342962186218428913854104695303582824380527944303101314001858682906231348862433272368123631365637178304885458338861802448570188554117964167503475280913236880556125344737801405458201115686212591197187362872371867422535988431431790675692513667201959557996806759399736768255570033502603920443358214020001194852673421660094560732608693056004670537445310232148707510968237000112132816002259550176418956876300830723492186422328144161978966566318820585054168915563112016500060377730379146061584181076339763963706989983546867908052167984555756820394110328783445679622225048008466735001436826921088307170943852341658159244474673358537494065918254338176027463369479244660798750214830641171774328724815159425102664922042772408649604760029919631408953400438215281549639380894743075846019963794612898289636616235030698606150181349021604378509656400864457273782872129144680468537402015837804768816449394580521081803494649800125314203054967463435396369696080416326870993755374569190097413307177064357109492494759525686860322431303309632600220097195208127766552314266604989096078162736769100988266271259000002801128366856915896592983107940850202862267426546053034948888231138750449737201070945921438856737959505515976918131373020460067500822199876735833165991339896712252774939924048740424017451774819570062462055770927825318499194987258547854407886612750752375133621187292104605) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece70 : AllMasks (middle 65536 3 region) 7 3 15232 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=24278490159867628806819466498794413124331537567451100724157446251942051735764831292287055721099271766068706891490595027823778100479016333667414590484930378894587824593885281237354551457857867971365944071654118530668813840163953700883343566866158553659553161643749481443812304481475822435365140161098508050763684375983518761978217861052185628864347285095012970297573110602409402454592923212400759222830908916697316342608515550093341321518184052187889154529713796176640980956301460061964456930440498015359934784162596146007908761712176892267250746106054684756299531612992684148512252786298831593834953195366796327870930743260883067672385448468978218157390360975767997191357763374064453851224403374040693499236999968752380107265602944943616122095448793527011416127673483086609062796844200899615179146417561843899434117724494554110256647538768076686934433026991944274932285062615453058950266676959792065356410625532443599625033161304850565328307142040987717996682675478519012812811100226071209790857401267923162689865829455673423888715351140899104554045459126160537246174962859350274114486322288526229015430786783833455063319847132134331557580582644288811767102889850687314547699581849055021902733450701367212414003002387279053543297138075981994585912234256388514540162775587399541210038634682218154533030337860138750708128319512147191379754770125408107273198229258474324910541356) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece71 : AllMasks (middle 65536 3 region) 7 5 15360 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=19698331272361955227531445488329524687183290084270618748985811980905587435304325252628170689524594241658352156798621655965403091073953720664633625506507191062387444504035821884347442455913642612252951862745856131998437532836194980507429423387466403408957269894515345297396162139606408001840762483825368775280434405938601918595879829375923221303478327396426667360230905579091523673477592630379609782349281779479998284379411435088382163097519919448677568172442234565760203970015182249341500675552880358706211871118951854528438702975348153016063073628155942251551031835924902239751808192262080042570148965304187597165397315835515819179197472223624695914024576956683069112926995338874689630288005273659929736456187682849554850818770991371580906264130184414805687468094819260536431909681139133085230014557885256060692021803942658) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece72 : AllMasks (middle 65536 3 region) 7 4 15488 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=96915719557306291365438977394410763166761315256025859524127136154461189516651629479722360331944083936322876767626583494205127132468056979599509600836086637036122171083898354454290893790010835213814327536735320142381181141621180668507564113296101014416540937168546421525978437439030407134471768674770830741955240561198380418935805754476287781314938855867995547916805078080656417963897891156978711999058471518277754448296782266022889144829199642290809786648995555720781006224105918973747651661048249431971386656974931155175273335996025930889932808119976256408341839698120912976993649090233949010163896561840865523908980243726996884208919150497410745324534498327340513627863300265853933883264144360215262452279115106973885386643395420469559125053480848356017988633289430493189141835445530758846818388384297695630115917947762548192343014436020710938135176103183515898452753667155435957696697940742158746882695968515368908625452042082856851896282181602873035281455550062689934785800414903764660271785305428972115642933955954513397015940941812696676879498929179595594050647861178440637282724801762858317457218811982400075260514451675881247730367603247004439802780292296668299603183812781387100749944483621266984606197827011188836829169274268208950005495750916695129186907587483713837442311686326545262079092469407210687729063444770229124136807327873300750206293518181293259338221469) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece73 : AllMasks (middle 65536 3 region) 7 4 15616 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=20722460358935584602731020485935066993337357198981533081206581219118525984502722358646203054901961388014350828264853692625953390581091406063052288478779130530537011009911306967822337702968485132645017763450438321255174296642498707929501328878435844621888048657104592984240582326140322932884656225354582078439761821386269110389205118459292140844056863174157790252456067000869195527251641404461833263645015925267675909663657933206414162623778520708300351251481650537917546582894215186311203077118725717873545567578674458306561510842367527239693560953134068972602006585686894871077965243087073474472988870808383886294609008083905104505404455416556421438701445483978851018519264195315304289257420892069158503769602509862042087735345782131411767432453280699789424142915380697615935176018970333757709740435912156595588850638846084743232392024403752792607062687665535761118428951066470999180485387913150363591022247839740563382289344772391697793577051603460630348593354600014701404368066202497306172974763951835282818890969620808004908400726610472882977497648322419444609145846441663082292707388667010949811002653622426465253144322030122139124706597019365259336763452607773965135457304559409875367434734586370245886135649093793471280940751422317698945967416996158126869143079029094170013696040895443766382254616081032541246914364917521794908561272105186679277819293814979279236040605) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece74 : AllMasks (middle 65536 3 region) 7 3 15744 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=24278490159867628110896766672088140028890242423543567589857419399623761549047054577739173311037843781850679340808042313558921244057909225930992991352299640754966939005804202699186404780220055948053220836547988963723765849834778585369444956890605603560462785540158264070071825381818685079466801884268687614865010798790354542207916128827457565758653970515793395369261936295355944354244938713857099895606361520535676866522923772653808646353409064160474416374000403699181465999152937258224874357942943183838949591796048979518874313725462720544772940963724591147635248781352464219000183995994788192074796488850962218404216826474287008817911812956032978065217018694194817845568097002673586286945284888439683165233686048536220089490201907356495855092186743432996676184325986711915230367307984894008120280146786975957223055259817294243231031506559506670631124789667877852784115115966318397188435657788309367997481453071885603292589751568639842761897374189909597346513958398823368620344741525473948775849626326991735128943108365663382596520340582432920054325543383867353308263012241302769634881405159079976143969709602035253465283910556932973072291840774053656178050486397656904709817664480126951857755249968009305737078175790685573937775679075742573987838599063652197232686346626837626921081789138661942559292643271549260655023195684743079063195016534437485538708090189776344075602476) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece75 : AllMasks (middle 65536 3 region) 7 4 15872 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=23906372099392145144843111407673492963716809029805709066637976631681298385400427595709673386522370790637069480148857511282195957597321041286519070654300821000721195462671720668322976872329685831721932991174086050812954107833737107008981928308775201824448630432068080768460597807007251442900258255081482439014202795993591894542490600801173470905599922108305655145227767382795860709645140002441611761424398533473525432149959300265675496141815930673445096338987116754707424409945043221467964511577889977933369169627020967787315280353674087253803793580593511006815709737278007112118726461439220047951724554103631181441283336742771067078004635072914830414854115715683055265131483702229134256927726176798651173447992120915054246566602802488366663986251769682495954368169228870794610007801453818034388078962834545003659508514366829165583640161834248492308930139803175854900366196978805240337768643601461177999962677150787816408819109698714426564288535903685796857903516282782211836825659340192929509964539567231932378206167812973526268720979787376302821669021063697799784576062684935456031819342068123739558008830760298499859327956661945483324700505422125021978290334186779504407754995423139055025018318109519306688585323635012257139764753026203177059332971889500321529518037778591004918194897709317996661611778207822162876859128733529049740994250925466920097440837672320453071275933) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece76 : AllMasks (middle 65536 3 region) 7 3 16000 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=24278490042002102372627434370664711327911738241935491433981821981294528545331655994189112579801534042335014393573668176779298424205119180716500220230977667463717410764496340907486559171898169829191198479323070141582057846978323997655885329014069695667137488127810829327228131343564830211715442506215796873564311702443707164031970592319632338940113790247080503735182414294249258739692458316282682957101685479800584150451285075880034584090135026244951264056144153967234925333513516158293779545257263632515672672966521072206880764669372564778544224760511850367978966662067740344513057821889371609323851982834771853149686015290422862399271344068758557332488520167705158814904343496763564768388330007261389374761275326882247655896659093018007096559618957766219181666318454048952250925096557915092744802061839629031056902888613789797993957716139798701045429991395035077721587893980654513239043409833627295564821458434285519643146919928376055691109797337322495481657550975819742858887903602268141620076405778474379748540679433327898053428755347695773972150673210196017325768931832738512550913348991803742864318976247890000383319037782553721084042393792813232151613949378408538282677203383888718725801852667400670180457855091682083317903396936689233597826277542251160748455031323002038764909953171320498596619614862586458974363142753424564587748482577775271708841872871259082115123756) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece77 : AllMasks (middle 65536 3 region) 7 3 16128 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=17835897879648877042324799626947630054095789348036591511542830690391955168880463953274392282208305786505122557168654735734057898696559803251057043675482251754839362750433909768042019554152965836234057088178482951527435128251768740959482358142834182462401075968448211461311440685860122566762202700555465644025893791392518349202335636044263845523103403383911490989908333248985165101361580185145870956248690487239637946466457996996704943970119964827290776423213653544990081471716997409420068095042167963062453942582978453893862215887860880314914809945724502696829145657002324419715233651466616105943541886944245595293261346685088485766738706880824941896995779535211949797047479844924445455343811546647948133131655254419602086491103487478394255893161349437055538694816365721200044879274648397667835553275808730673351571842489342588634584858188707733134038708344761739030384306889071714516237572939126884748979566505230319705565189427121177432217893366595353518799290718420939197867028065721477412962584370903814134737036086287435715956389751906901413327618454996576216041818386725159791633672881371024253420681003661726885207226783788988798117054499614287136265739305698165556050377959206475257842984308990779362184379539050742752308527757353098347332364510630333314760820756028818683006445665412833462681269404381565048234308343470742377879034906699933080596302239829348844440108) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece78 : AllMasks (middle 65536 3 region) 7 2 16256 :=
  mid_block (s:=target) (m:=65536) (l:=3) (z:=79279101376649997273910178277996131640376260859391065623825129936678824590570533936837277896687789963719565043327640092280972076620415568732565173372584558550070558446504614355514679659170204893492636525403799038221150102145805315872702523177926775498984584391632485249759687142194657401050948591449277896326362982891456956017874619498419265172057291845841732012830383405942734582868395324645930934790093873582721570581724314897505350848195177225405008904111033154144956596737557968645774365123609525565026683391325983213157872857601228227499209766682775972894362021609014118143807893854970793652064913037530940227820173606657173388837898199792970517943120309515131260281522829412904214679581193236613588623924916176812439824624085997084695534760900274469073380965410658893962386279498893986153445508369757593917488530065309) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece79 : AllMasks (middle 131072 0 region) 13 11 0 :=
  mid_block (s:=target) (m:=131072) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece80 : AllMasks (middle 131072 0 region) 13 10 8192 :=
  mid_block (s:=target) (m:=131072) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece81 : AllMasks (middle 196608 2 region) 12 9 0 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece82 : AllMasks (middle 196608 2 region) 11 8 4096 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece83 : AllMasks (middle 196608 2 region) 10 7 6144 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece84 : AllMasks (middle 196608 2 region) 10 6 7168 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece85 : AllMasks (middle 196608 2 region) 11 8 8192 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece86 : AllMasks (middle 196608 2 region) 10 7 10240 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece87 : AllMasks (middle 196608 2 region) 10 6 11264 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece88 : AllMasks (middle 196608 2 region) 10 7 12288 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece89 : AllMasks (middle 196608 2 region) 10 6 13312 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece90 : AllMasks (middle 196608 2 region) 10 6 14336 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece91 : AllMasks (middle 196608 2 region) 10 5 15360 :=
  mid_block (s:=target) (m:=196608) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem total : AllMasks (closeHalf 18 (Selected region)) 18 12 0 :=
  (split_masks (split_masks (assemble (Q:=region) (m:=0) (l:=1) (a:=1) (c:=12) (by decide +kernel) (split_masks (split_masks piece0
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
 (assemble (Q:=region) (m:=65536) (l:=3) (a:=2) (c:=11) (by decide +kernel) (split_masks (split_masks (split_masks (split_masks piece14
 piece15)
 (split_masks piece16
 (split_masks piece17
 (split_masks piece18
 (split_masks piece19
 piece20)))))
 (split_masks (split_masks piece21
 (split_masks piece22
 (split_masks piece23
 (split_masks piece24
 piece25))))
 (split_masks (split_masks piece26
 (split_masks piece27
 (split_masks piece28
 piece29)))
 (split_masks (split_masks piece30
 (split_masks piece31
 piece32))
 (split_masks (split_masks piece33
 piece34)
 (split_masks piece35
 piece36))))))
 (split_masks (split_masks (split_masks piece37
 (split_masks piece38
 (split_masks piece39
 (split_masks piece40
 piece41))))
 (split_masks (split_masks piece42
 (split_masks piece43
 (split_masks piece44
 piece45)))
 (split_masks (split_masks piece46
 (split_masks piece47
 piece48))
 (split_masks (split_masks piece49
 piece50)
 (split_masks piece51
 piece52)))))
 (split_masks (split_masks (split_masks piece53
 (split_masks piece54
 (split_masks piece55
 piece56)))
 (split_masks (split_masks piece57
 (split_masks piece58
 piece59))
 (split_masks (split_masks piece60
 piece61)
 (split_masks piece62
 piece63))))
 (split_masks (split_masks (split_masks piece64
 (split_masks piece65
 piece66))
 (split_masks (split_masks piece67
 piece68)
 (split_masks piece69
 piece70)))
 (split_masks (split_masks (split_masks piece71
 piece72)
 (split_masks piece73
 piece74))
 (split_masks (split_masks piece75
 piece76)
 (split_masks piece77
 piece78)))))))))
 (split_masks (assemble (Q:=region) (m:=131072) (l:=0) (a:=0) (c:=11) (by decide +kernel) (split_masks piece79
 piece80))
 (assemble (Q:=region) (m:=196608) (l:=2) (a:=1) (c:=10) (by decide +kernel) (split_masks (split_masks piece81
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
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1.H3 := by
  intro A ha c0 c1 R B hr hR hb hB
  obtain ⟨m,hm,h⟩ := mask A
  rw [ha] at hm
  apply project h
  have l0 : m.testBit 0 = true ↔ (0 : Fin 18) ∈ A := h 0
  have r0 : m.testBit 17 = true ↔ (17 : Fin 18) ∈ A := h 17
  have e0 : pair0 m = true ↔ ((0 : Fin 18) ∈ A ↔ (17 : Fin 18) ∈ A) := by
    unfold pair0
    rw [beq_iff_eq, Bool.eq_iff_iff, l0, r0]
  have t0 : pair0 m = false := Bool.eq_false_iff.mpr (fun eq => c0 (e0.mp eq))
  have l1 : m.testBit 1 = true ↔ (1 : Fin 18) ∈ A := h 1
  have r1 : m.testBit 16 = true ↔ (16 : Fin 18) ∈ A := h 16
  have e1 : pair1 m = true ↔ ((1 : Fin 18) ∈ A ↔ (16 : Fin 18) ∈ A) := by
    unfold pair1
    rw [beq_iff_eq, Bool.eq_iff_iff, l1, r1]
  have t1 : pair1 m = true := e1.mpr c1
  have pass : qualifies m = true := by
    simp [qualifies,t0,t1]
  have done := result m hm pass
  dsimp only [region,Plan.goal,target] at done
  exact done _ _ (by omega) (by omega) (by omega) (by omega)
