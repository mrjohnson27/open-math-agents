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

def qualifies (m : ℕ) : Bool := (pair0 m == false) && (pair1 m == false)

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
private theorem piece0 : AllMasks (middle 0 3 region) 11 10 0 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=13458706187946669520962679825938260798507725678355693426434723313820549967432955447954302801410334813620386785910492104842287988381083304203212946280764683614575019656227617351781987715920237389775713200247675556960931637153925857075152543482476647426153822998409641785986441251363008143966482520502251458514303083539988608331114445633677020744729131766788488429387333112314264125182911373739287984520637468364493691113200168191433146141665889561829379696318169235134899618059) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece1 : AllMasks (middle 0 3 region) 10 9 2048 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=14025902544926188289959307666660231268406707432529912861807728371822585506488728364865837433627613298291273855629900966944129293713517643878797351132809963020581777348090380193870628332824865378663740247332975327292056145907580774268479974645385781635322397208770078613439298815028238139507842553562628525249480302825082831055272016739175471893489463416594929488007231989295859842155908694133) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece2 : AllMasks (middle 0 3 region) 9 8 3072 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=21125748729911862199620393715268947293908484301350956833905951403536348901857741368709004659939332035183440740255868153211595102127106770130048291740176321304773841937217216358040217686101215879575745933139917413865157994940466857333891261835384486972872796532312405798989418740997051609863298788606567832828832385274525678951103914336973379826451742835) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece3 : AllMasks (middle 0 3 region) 9 7 3584 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=218852668075291198188543654731396995090264637596375748316612989126502435204721500123765529459096049510140718147960441997979942724341297573481404359294295228533709632310023200111793338375379494962508736337045435283947902485443151053392482919109337191444995202713594514912185645529186656912006593494324251735362632773066424766669422786716145830195571193735366157794312193964412513130914168817759552929718754267922787701067212808084896221909843311935293443145029096520807777331291313284419650136371412456826006728953239808038868475846735799519760380979632187796185776673483779455268299781127705492966908651992465635788035826283856110276957624940867855085800662462386405464232148363473391745367432635202994821503928440244248691210996905583521792597705102016529799200936084366035293967162504344178470289346371125464290032564156138674650104613849204746948435625525913792980670379897391296059168191050361479134296257774948499250072320856825832776250625004019347369435382458221983782083728395585262938228796117907410355571725661654366640159571940952457334425841501047216565178677454931684344995830825020450563862839494877203261140331508721683619900476327447670758875281902422213190931925392377670622685184680247944229618871294641956810292482947780331689810061366816786423377107226177013234514439792605270311442257963249952684052921808943182335481279896827115762002452873932468880748852263111210570022885224147592206973123432630991086937886535048710912104975877553403525678737350516550815631736512310303873400186626494963438467902601903389922382720403339367457636545625279621808442567589691060434632313298042953472316535495182800547131235332630598078874514328147275411948685607040652153071434761522079992053572081862698244333448591157095950552455134998029790910143130832492233055568045212682) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece4 : AllMasks (middle 0 3 region) 10 9 4096 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=865993314777315033957514224728964735937564592311909763556781095688689261146022314354976020604564018011285319738728920792073225067813367357275842047395531622943874828797431657528905010521984130773639562650727943565246831907982952253176481858455448685218845396564254650869327536608210988172176927605201805524882455832009368141288468228144702742663742250716343210314947668262167764814781743219) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece5 : AllMasks (middle 0 3 region) 10 8 5120 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=6272094808994713873506733630945908631558407923431756697824662323342747910634114844371731043252436748732375426491157477234747548886236313319144399613037112056598736035727819060423087192327120521780007982854152440519356589064446670001249796645451163281462923405264070086117178676245247028638966277488591436960813876235708442011289495679251910821853247635730583249762444496379345139237279872141633352576013573766603937314194200065389751347033709667473624062438238110151154796431933782302131133524620366818541712528804321893525552895018937226423845161739614141985763635153181843708863806369758916790021004596044153364586939565923333385896135271149246293379922427996974433034698330898699765584425874181538567862925393086081143724423202583125650600636609122384729096934518181704047206408400918287007769636144190717155265990162141400311261174397485292736006826987313715802795637938790484130341341581296952007002193472910294058844344631935695793284090356955417455128754348404842562968947105352207551525254561197166222824212123376250415953266416588256522053824035763775219786852775736416432688384495132931052145119805343399232881739744230579036142095347737371862444591369634291697083908120338966011414614625502166925758371732640369061929635950274789374383271478335672046466073048804783793742678322293449965678963791398315268846385661670532361891916671156084394099810125827863796016150585055084268044083679306219385152520981398699554162471778373460901448748308324232167769854193377484821819775074803043782387434127877415126639868468195793583233467071595011300844848244622967815363030895353255423517117587185844443815500771620766035370084928675499720845203569168257263830102083319315738069584792209966040056629139610438930747180306842277878215600340634237752741436068581467843921039) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece6 : AllMasks (middle 0 3 region) 9 8 6144 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=188419618977347604145860392298167263690273956188375188708981723354613241380825981418766156870188158129478905575571103654452788147666610910442129467514775574612274477436806615525257274871019972569725807837161604638601971779267792436279717883319729802283312773323563226558757195737237492064933872647754310264402071283233695608305273096493895187598671987) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece7 : AllMasks (middle 0 3 region) 9 7 6656 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=916725729521130207903977123856867414628407596310579656516660305371676252619464772743006272896130718991776681432164248707312703131783170944368605082418358775667501705826120359719938281262920604592695850643156200215322471398359032060982353421016726944090887865959620361669701390656305519198224316311324478693360505487967076602066512200322049305319908568887419932233368756591997209470873661926946168382160112834949403871195935329356725121465649416777360660250056081535574431975251120196237130498307446837825738757155545299441841203079978114562764873710050985818054030534116529873202036409711981983034679334396186240870403419530611120082862555757615964607187816789502529615906268954815635639791858300063310482938205317143100740633157601730783019248257077098181581297389103987850053921497605439506129334777692609855432298489890860133153121600651649407083817448993750225072803707539680026424713685916290782080842163193754091291225905331184146741253710924158445300302004571765497405460678185773822391992727505968498035234651870723082265204132571706968868494433401892417035853542686316859158625940215666964090456138713374804829023971183417092932195154643325883899516632560618850315119840184524946336173742436070645642284676260157684240334555258694226554044946035327546309630675811142163035240286204305823921688501497617797290274511245863405096490222347935118385339974019627075055421365622013514761448235972823970961151860123345039403058656865979451244189976933939161554986533707338046267327983630232095782997123695901263397788962754238521319526684546682341091561955820870448892862744668168773659647516009941738189597973302657107639353895883043132925801686795421134847704654394963186120309103782851235212456037685080235824064441813474695177429892036211173077265592662866432011796095310644374263039184004394235479406769593878831051281073324) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece8 : AllMasks (middle 0 3 region) 9 7 7168 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=228616124461342467063644388248988196117481500990439837020872684936308908684794896037546356964888239162659018900266618212451540848712539019344121900031586815883351401470998491809053903582815245775536690480640775251583444870747340299587292577421852627132481162394316001023471647114050828154824034784740583930406152372185187163442256798431506035561793818504921821582579765236501817613739915766240328037541610127987977294654519876035595215888635298510225121134876718241278244939820270598816702532329204196951269210466456363945879221794532808271906665910474611019601262940483089651907392762740840472274220588905904196808238244877626075828981775299493315612312277965512657216703774619218593646393851885938563313879453715752511721891350524298529717152031985365698002832264945149306657052339301945662650812307314542175772330322703631943883399320900726955876313425118275374843921724622240910836205839440555346147943729289712065671374789100215212021103806408677504085159673496272832960486088799516812211767385860553694779512323581313626271881967911755734936848809166577556618292291062415425990579448677476494826078017132140330065238827658569819063789549828047106503574231741326903484916067401284164443339295719058983769584889084371911781481217514950854573766052682744591729488115270138573394710105617048960543966143987087626387932563083431514613324517577479371523561906186334498820909433201680385992656157698053059881047622664) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece9 : AllMasks (middle 0 3 region) 8 6 7680 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=18950095853662560491713242156686976619470048805279936099842218367799879083040597102411348486517573529881736081464680372678100221190064600182299034152004469589834651767718820257888538051980207655817057684810476318968555811812193152423073229295091279118909281333000999934572735484420190725007752723735490491394055357726716036806032630716302632401536409646499189749300452808856357930590065843724409021796322865270132887735561575306330445510447979869496156279882368688841043495230012988771899908254876405558628534429700850434181562191500118584981258116805536348035130228140660428468478334935895446884150045511807657194070820340299007469602954658122380019793101860573162103532492688079178690685676489078443453608907369488078331516391159121987633176891159406428246153756616228275086785451195150241243915309111604075668930728409985212102068275249709922161645037221561605249400941315064926288153572341642486154750474434443981215393301054167174333042354278364710336260698520974328033492986562237465904942524013955364276379991960526000128703833004866870812227498475841604972818497756564549032521232861229155205) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece10 : AllMasks (middle 0 3 region) 7 5 7936 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=17024046339834726815018055762680334617707916434779799716039692453665849446345795901607945041473038743606576690286671861645181939880614524076269233680356171054446534979358328606479942209047455897542407877939486827610089999330502680513627812229583573984614756168681616906869518723536499798444285709297895396272114455441301221560525782397245721264524297658207250498181374282477074726549621942128412178143900118010863173283615690705817411651645371880998258726620988504861104217315786089001423163611351703977856754449062913526918917616112620055037445366024857414576058788557193382390561473675931723662434815081382114189446030866753065315182964325916606919100145701269149805530256238713069323435222529145549077086220154806461595702389167510217352127536247979268744688922681924276505617357973030998570682296923679212471081390768898) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece11 : AllMasks (middle 0 3 region) 7 4 8064 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=21044829749186820256024779072905193768088139236428463963597788844699025620876655132112824729704430826700108548099320835745369353663962501893133771606091977830382946630156199191483023006779805362374099107989402203308654849008626040540470939375264496991440504497303152801625891946827503563697563221672348668731383792170482164174411503775655332966267037424892046960946934685929362912129755746650321729087264940189131391065477174746993260723180184741719376488080350438762215538767000429541014412445489682977069282982963462603719382268015702259672724176703009927334687184514313402509903270200092316125676148906367583861903738860516772306494184315034788284325096328060494107407932876191622014258196553953757672923071163672521616596861477625967486663736097226045392299201045635719638179695279620264143631642725763948572096658429909743478485052299780330032695518687733436766678224098421941832452175786388224736211970732673906039719575062049524369719344741866311687674341941460816432284725079813357831750901250085788965291936219532066464078234345352172511293734316096866174220248176431251448615339757690889011689020523319234606397620124536563657454137242864908969618395131618183146337963696647921028196016468614054230646246616205128338915445800876520835723916946127829541104655767921525447510893067187386693761333866380906250615730821146141607738084178369287430417422856602805962999709) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece12 : AllMasks (middle 0 3 region) 10 9 8192 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=3416308868052504930551125787692533443858542751695848692927099783453111004162527129171888046377095024738421298387726755143449998956348315000632457628380267138778363592068007765017142281354261837739700743262980580570641287002206562547584238141335479596142848331332191479323766607064763512317370177792534599165463619274024228400069147194211392776279996186023651430515609884250595277324985041011) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece13 : AllMasks (middle 0 3 region) 10 8 9216 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=17827494438807481055729138015233318190503614284536810199104655678820094997869072489818973596672493085225956512886266052346262195375600074426701644180514467565019461095017183257106595388247762468680244244364417378037704039515980167458858748982773492834363484012271954579420315373940455826333132412454392059274586320230189212370305175642527514425440848293154543908204031761769733351654290062640909343587994921287721129930747638156064239288961944514838910234637604514745181548771970448684231542741906662468719073844042867503143507848300597696526142483539508654509938771157849167437911018365420540938454647010752639282979043739881063444023905163515049915986295416167943786926038985890297804066263207569660546198006502391625756931144843999112415153909150689134209639804197933403236172387677172846474254462092268788814636749930340976030517604206879458331741744532437343270937596825588838510398396165778923659285218194483105252184039923188935840239804656658888850547132510306670576745581923825575654921379533342289519180296003955135451799375563101137305915346190775711687524837832875089019592762261528831137678398966144958704286811533981415963246384610784019045191020416955055889073184561172438043245524349022499430859196409763235579138581814408671239334809685900255973050647113792457327474980415809841045544728051351494274248543634337617318827463228865622510367374491435833091983365040886945082793541378181694887380058392883916270942021642647431895430327542649776361607439337669148304898043883336737694748376483827881865070013021879887787956761393762267260521164508266958315570768424792721030551739910271366453689385701392130845285803249401146033776847812273860813961087915117383584213963448849128052677914236531449383547418465554408275208908831370497252290938711035515962504) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece14 : AllMasks (middle 0 3 region) 10 8 10240 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=4673370702166748313841950208353735080775840676918898856828181110613997064756825545173968876208482083807405082859236202988865642832960109915912168930411875578141550005413306580761167512353419038641524619512675732260236777862473368419939298868945568143045845347508320998532562585604779124486391235843545881824946527181349587126110489811502111773060727969384789772955706268220359407836867842773323416543765640712494496578672929582618491091387036082527650276018296427076772360849102451109780408091842056541348015499877680859566137753372957707844995937287943186441636717925033310311573485272291080661884634811784658369978371378223327830188568685825457753679222668858524129198275266323934581864911147634739319121161763518166803584364121339118938145715215774139520638646320675050375787195073609963167304433180000045915190623194963009489226053353070033734380018026219681737141609477309705243750470685143898314920700123077143316997400529181706052681234341715474346539475496022560887781503180144247560858304033358838519779535783653397535476754444877003337828167445615384217070870170044644919343452388499420346756360214069154883549198405092066225265336790300461911803912650337427589003262393885557417958110218422710792873255370465803864254029945572375511163919729005566646638880340362071869780309431631798261349918892390356247242814901505177310386938805407491677861905695822220059678358472296434856447954812818865799427220869800466665626903384503422043939802695642088323228986698597802834245065243539156759541766879360771893118284286916394146515530467073653714364237417780033798310599194988988661022415755484588492523156311889381075212679910830046540084789554822897878812418077521436707115115389315158807668754746604682429667375470556355228020545938931950435153861036814279275250386059) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece15 : AllMasks (middle 0 3 region) 9 7 11264 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=34741247123012139993979348159818699368339093525581429744331251320138041529781931366696187442981153415689108182164021087268737430534712069050210043546833273182056252744005630961516492473611510912065449584635174924781992034052562579548223652549656581487939313385982001903209758609503280528287836973847852077547700600084775822446408166433005230110544988078636506438046728117970418229448436960102503887593090239369445989827011081317653207579625722232440116100855239974975553997257299811420032223353837429339676107396706428664019439226400523489317911136322062504013908016101761654143991705160113039238375539183944407267306786560094972336048733828136543525955926776061881208918463015836803077300755350478127603882714423796893052147728079118410910462715863795081614668567549405389933599790011362159948265005766846294558839567324553425652081899901157502679326687131532363135081833067721869900621850343677206134657619741737583904341893901070850804435714197503863478615055160844868214349690710740805199588108839349889820689664180692117519620106108812637905601976595225324560766114534976658667210836158075014550647226256386137921077234623855354883995575508263901382620976277534470420562391848824843485065842500935430060676219379895767820673656040479113082945099341827634241317383240920111982459157808560921033390936652806924616822905640951764661317649059244368647082533143472582404241904466729955532848982283412468523414520840) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece16 : AllMasks (middle 0 3 region) 8 6 11776 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=11518526493147070693138611503429351888790998197088566288823017857529988855548444803579056584811356417229359207159285439192270556317587936249564041418106416071882462491553452187825539386864683718842736670571382055371965775420695194335682716124473908121524578997523491063342408454791757168048088826037760969212074484418497556826044630244796524363916855159002364177896709107852750501883022985923079199145316336648699960781317032403935039352978571703067710850820526794451331529206811664216096946501527921854889873104808509403960502244719358508425917300361145444495859424780365871638790093822471585358433640424242672688184999266173623761251846728940675054446157129096664112513674229987229869444329969113721285721170460308364889617400787329459333758421318338339218856529419436195766045651342136321887416222595951473009738556417401587297593312472337240122503300447324617726561719325213738916818986084305444949075967025105624593098510625463988995869716988254677366709928057628004288307364250494099485649881353908119255728388623133738963035178363838565871674023845387464080055704393494500545036984732152431493) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece17 : AllMasks (middle 0 3 region) 7 5 12032 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=251633783624936721516105661137227929171189791354024435943361141721823601699676093372609928856211949401393971892875996282515244254070293314474491636015432085574333659167408478022231787833556735049983609079061661337955623150826509027279710324269401235650779963160426005962829168984936026421003520579536540361612217905771064025224388680533694395156455108251811398715754188324714577044090618619448223030247542815272305411411002948571531743643518573150540034658739414277505330697188913677571891455290974320303604650961452936019194302575006976368361612752548308486490197378834184511429172711450834655516113900029569722683174937610497869560924548459398269874738786841012106057688917415042875285558041272667925623062987809286726158855077285138718506179296181841570303528927089960429043259921571705969233011456316396380909943274013442) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece18 : AllMasks (middle 0 3 region) 7 4 12160 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=14353877657165248487469049936381255489706670388717467583707070337984111157428819122134517130574043879031323089536788771030389170199878778429629346427150610396646768519853366182575076146419420164335094016881969999580038734012418158114933173560402294255205624303729016177681388680300464376596485242023398121558623171665512537847641692855409174523090258319766285221739581398399472324402432970262483895624704157931754826550874527255490187408855275633689604693530476547517745139090382233629317127870944630555386890401973175104586015596695100519714383956085320734143895575474791759412226707396577012413168413526492378800155294349687348449786235474364884680000088067962987366857496633379901004029011107271389888768122995147925814728766560817109151705067077092504073886451767148540578198964465710286831970547829558122759607407096580422919273586037278009326290574750721233912382350749129009869130555164709769445197270914579042527712596528473204471367239351351619047232680942764754651994977940756086869857691409020116004344692720121413804949370804792940333107395070076330334383470082019658450983129318022128127968234540279451012903650132656607192444221079043047839255226135786692435882847762679025477039992007522763508616739708319710458793923974114985777158299649992196226361514957005432860425426274835881124046163093648719658438861934187541103830480974146612659299455129086053425547165) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece19 : AllMasks (middle 0 3 region) 9 8 12288 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=439510046590863074422344090283980572921699006393480914329055634168621912273950500337521920949417998228872179193216367753735584922814312204247984517943240225197811357217390849839591127755248757560753941237287451993690102334777699433396602766552303030774675974634828405612104497221515577884408848114213478333044352041560502296910112962112356671718948979) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece20 : AllMasks (middle 0 3 region) 9 7 12800 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=4811288965267195332034000970789679051639504636496423249608886597643861187545216832661714683702344197417842846713051454391332394550748995759801530220714797780362644466278474246000748246713986565254052690684094506894365793131431030348410296308034014884148037657055339243323442110176010890586597194571885150170973067680678603069655868336190444879706930073294604304242341578702913481108910415552621789872870162160554549715731111563194550849290716633550708066343958379417163743796081984038127003116109510070314583265291530467875006486335162598678998576376815454381906391233605867937369537634561480091185021879106605803720075138339413510362788532095117039776607494004039074853533685258292859484511977904851006628642869812013179095581977695716990314556241288553198415551907537202253680375300036667582439643289459614353915247700746771747651008374328148183118807107068951189584729326503076647224933225752808742158408432277185777280029514381381763501350822637517383477124097584839395966779319394158125185439430366585344371883915291794799715737950784146058570706266271739753491543927404892866666720468120336120960100240325146855263337292820209529932119680573185143650938245897815969920613302228908768752645022652766840627406370765031553583044419612876233897360408238440658615921061857344654919437202670736329798010288686070075059375282937490003287751722609706979340566100694217236743578099447550074293422855544333157467168664219014878183373186659349132127191796725350055233163020279978299525456115986417874771447258167996087954584471317572207877030699579584187359571825048109983544467507529806747076183137682460666475663228149519017521440897298241618923307475294401692875899585246045639580619342218250) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece21 : AllMasks (middle 0 3 region) 9 7 13312 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=351035954844584853693951937511647656353786624310698060513200383804428324524415375085302850725817517270931737169350838108645775086832539741756431019210926509020322628431069125876873387875853104711490108551414862103320724719332700224652042629040136740504009139318964635711788390938668533611390612368618332215071825163454246048644996796972234773195282306636495178804997829624800040329470142715711208262612951747406234015752979960954469889274106510791854394971410834810453090729661372250219201677339843402613369598998455098167790775945006795972094262123537175913575562656713088666506735934583711771333550588694333083253708077488794573141833595442112819766563092858796171844146861033296609862485013502344405109092686746901454491698974423039564044383896336278622851317310058228196592403519884427379399366413213682449094768673527736349870503220222320167465406764667142264435159680941685771396915729468946548425970933878463208807145428555445761127084325944470621584781349933519912372992707727754928655399063343637424749817191928535481743186555054131590998233238021110462252800703514177424889072560389695057613494915335889135673713808991348639064691144528472345427125127754344084087545028472821490701511271386857950534199783919885150032666331053042457150757524287696971851604541747363607115280084443123167434367936841376395472612247254723760191367652889064459459936978755583908586371161679369932088244244423463857629128611279711601579638541297834230367273146318316045472) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece22 : AllMasks (middle 0 3 region) 8 6 13824 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=20387163438778417345332547133843870238658976901389002570448680178898341714297625488577756394180962354249371560430718367184834139930581146023705326999060600291501510795857297695665289808416364267978175862883185719240641268492829675074539157487895892721024504894035043777384525357126044375022017091683490819344428794486753184927958678262916031491232564213878281956887417537862351290728365375401803502144266437648423178183833215781528884570383009377442392043906276507019881809296757545496617197205834743366204035530540580464439648952161814161667404373985311672379837403576658815410452086728209102591950668178177975077387720774173754406826240177818555483485568948985856897952159762032566964094157495679208637748249514336857019767326079614124502413177762245687621191699569926519336242746124567283370782308377796223226712217016314733022298595179104036661483903454693565766246731932653178287956207919231479803588941204494002632091970046851081805030055437462075009852328751160594441431706084225642432125749333521953329668463698542665483443171946517312616920588785349441594034960419169843343215377782049801093) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece23 : AllMasks (middle 0 3 region) 7 5 14080 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=18401396389759938321649645500604109508254575186914663601049407264977656115961987626349337916454066731864087500102096888702857480042180806027069560691023926251504499119631518551251799344716171900349651623488456856242286217709388232459236809981877570877187743078512068269539846613300455032661942011336091887127023804157771116773409912139562030559189430553459501277600979150715490402779065478350122250033665925752724196003328769362631575796847867357234449156713442837892351512586758619849479992962060215439888550390282978613077660919564289078417113290527519629580789371223724534165118099871439489172447097852777133701786585722581510280155326058709591037165521347664068840139823000386526615529378917318355921822684849813553156210474952643738008640898284562136410694755384623641508316620233988869461204804005656717214836195525378) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece24 : AllMasks (middle 0 3 region) 7 4 14208 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=22636782689746042790621083052708511668881576824854884313505545690836308264019268470688303633429487634163182834863150633699205237462226155987996148888313467998508307934104921234816220217123699516807432576102630260054952198421686549057549896270313469653154334563235206857041642375065252979288624957850939891831481164261772565412203240092917198892680223176678182510348778814341008273598425949845415165835297590575148964180188644531972056876759897501819326400578527939410361510699976125036056405834050002181494905689881401075921077798060815435744587624968598891164815977416082508044729920315192137790477876176173473425663074312089309678427139746058450259729190690014996947748468961992965036662243671839872211974671591697645685034852633724700368741572243788781205334586927803143414798519969681634523191350267623589466063304448960363364613275975237177835809809923754962196700125882707877337749171187062063759071559800336305320511728284632981216298965579816276903393372500559222061418324592759087228065452536254343612865937381228292805194920025096233491402299535867383519847570299936957697048290997538659824221700034936215245825691819207160642749947604695728028650238449993896608038174802227974712132352795531149861648968065517049523573049983637815447479778598661164858772592152071037973451264832982128317537780202698076435068469597536771318138570346988919461849929292501456902883229) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece25 : AllMasks (middle 0 3 region) 9 7 14336 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=61488268055814073105066528744563778014729602677718591495396889677706041113957617340491869564385361866466609121459589205120083786758443411092780038597572731812221441401815775596244867121686382340393324051556325429315343736834573612443128638584428845890954782849575803607906146868123384665940355513390345603700056821161230602933536140664467793291858578255793483385460888244437239244994937282916390881214837583125812924887470762917005274411314214890433236823937512420528305891007575709719890248199750286090406052966365405879187863129037518826510340286560168776552017769196492102828453958495250509854365822284881790139976437922618055946958672086185969604750624981529956476801482253926971621201214192542240251998132275684860714149295013906703990041453231119049458273633671382772270647810302825876288419462502469035631562324253270128254936835739160851436224123416707271670995458897512794061649984367769517218135466947890300160264721006663933833691627410720431604480710405624261478622373015975752293967275912546328644151406088630243531133489513450783487919524556559000759151603865896008944437400092303839986930357419207229872249161012225966182306026287523413931967433957231458805173262606357075113200210006783429347025035620182994560163112871322171244872124205915517809654336967888780967876111108981878909006808098613691776904487850333481729998386439799451018694306817295798868166363368692326905173893581016558112829801480) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece26 : AllMasks (middle 0 3 region) 8 6 14848 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=20387163438778417345332547133843801608287649685669592812527055158820620739704078448061752635027131177566774008155488367498392323938061217784923281790385840444663539983937415859765636128786457334915758185431071607126611092042826973541634186860570051269901188215815261478962716678486377858192569059736189274760005758628828389736571067791367403662878246138577147278262558214268922534734475911078790160059592597718677872879259866929214612713996097589778813112288110941509355759610499251257494225016864937952887041029273525282002270942061417685089860165952359491779437023186458064767327235178270822200729116277132532761490495037297379603876377075924956803903076923742757041249323587140442047155813560631620708930327494356756750421056082660443253857500324282524174792950571987077294857767938645978475528460446188927214500167409532016561523551508453568519458367364445892262470222692889943375102476286113646314810813979544599135240870214371526117389637627112683792791204138208497881718426856406166266937174895107201296793518376364985175307166014350322273063875392426912129850116814367643499014706286078133125) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece27 : AllMasks (middle 0 3 region) 7 5 15104 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=73605585559039753286598582002416190250697633938306593473536715653911982834242038014063756097154603782465729871593093306640811517961413502574859809220477256443946621024667774570361104352795710263488666936782826884592917528721458748711830401627076368619632442590729482727020738534943242129155027150891256045042326796106138181056738816611043359623192271548753528287913328498270453540930163758281948502810132251913818983503939793736843412494237840689014687916456294079795837555436082799345047421024713070982009886116218246361694687900196349006036671868379728217155870417898718294271062582721615933106218301965978902193527326781708343103322447028579611883521923613062686208668796729406778467835635533620010259972632298681662348090757029362964217664291023362655435547520643551885342065433115335149475220584102773120998022468272898) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece28 : AllMasks (middle 0 3 region) 7 4 15232 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=22636782689746042790621083052708435632336986620940585168711805907262514476819418554280774717053431361294409212992622591848882621523840544254079037714210866445582635523450585196521110092112121614049249203709347175032929306503203964228784314108137799032477308319252909371117607967427952964801189026200700354849866345937991639297633145259047001224635800494096469214069758105642037753974122987019247545473987779356859117034786433382504191781587126293222394326059205056882801445100044245679874269688156614549857177965371369282659178014177872709289633510000123648041509551909134037190419862110585612382612941485400896013359271557754302784626651795040257818180632309309889249429024416434390139512481287698987209283227431340839203201779854551986866505947865997126550433707145275259089992761330564018828275356685580752672878680155685354648063148033276008539230289206235616330530722545877143747773662450212129761083624278659459899007874542559537504348906920623693610456583953831782773907886594306877847113579940765648694510131594313178472432400406118859036776279908102191148289887872057472247276137321564514435158581980562338146031874027158913112353256943516998062781911885004623297099034160232164711278702297220539738979821547172455524247137523891095880784121857650885683687580526535929169796105114693161281897620956275418821902021002245452268629903437268969088812155391556534786787229) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece29 : AllMasks (middle 0 3 region) 8 6 15360 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=20387163438778417345332547282415041990207058828722036280579422697169040642627081553952354683557374728023080233104683124157730812862000052832697867684914561237899758761761139151973065740136296412744344268701717977435653202510879214109776342180761145435876894887292211078864045949049983590208644829574983015178692189735933389611420448701789605387325817520527142709337139051472932504630236833887797206455689408169135983467705297096273783612324323575249554633123433732832522401789461270626834045459574858119128554476310051894555068936744136674233665903275729204745059217263510502504057427933585092716901570762840767501837269169995973836786766331122282133026559346775409401821764950654812000575642100676636851191731049483831212850568061780218962708463042419293589576655872440848767013865555914701464394898727052906757041777208878221915258776025236788182586837206690627868289382811414423097048301003932042166553825817806295368330163744244336846448875469465992931189849633233943948554182587907405869257246567993362706176033082575698729478020199448450962267262942275445048117312704974004002984957413946491781) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece30 : AllMasks (middle 0 3 region) 7 5 15616 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=18401396389759938321649637052309034169674061830048112401791462741749151206649188676587574720220061496076820374629360683145322382324786577862330792614285697417219084123286480895783787374692050732425794591781325089735355959007425027350072907083573160589499422113320995031945430565352257992024930500198568350651393903326483762719403504298000837785253653010284641025360873060541589697975754519927616106259268367597973493562275281560192672206704095843167653209860097010822699732028719927849166193180981077192584165722218429825535441280095985798207827233220481261415483175429771974042265855980676703477628681437604592876949288282385871268883359608468452748711808455036311598372713180709191235637929126728382211351545529464105830224490322127686174701511153045934671355730771929225177411101885098247876654062005718569542043154187010) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece31 : AllMasks (middle 0 3 region) 7 4 15744 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=14353689352355450329250960786069283630656745914096561413190966915136171686893188179635364570601530295294834262957226888657189401647936516873811538208575383404614617367700700974965163535190834081553789632513268323758496628263706907446724127534549861364499152978724132248224903030233421915194929121864989512729400315125528639088345947922576920637088897569655026974112495091047885308104178829345883907514740967874341842153850822773639170159884480408859308094198524848967856029427071245832857360442210604397882315245404945543983516265903261929016767010919007504457731672608942038776041617823826425823778149156498423325336473722674358880841384060123078975926164730353646401938898463920786546915642988506269508827904750376861224136174291592136519587924109800904233932226980095743093498195702867758249331493683545978422041195770853594670684134509629107633721716594868302909880156644865033471183999444404727287868516694756770517037392731627381307312550482378341048053175549825524989880746708769994403599305732436051719901941749930743600102199890739305232912593815143593792335306730402900185788463694098344366920366342263413721220001092898188427581115560578241804716036773377924535329928890864244435865641164127655667071358791004348324746302471347163731147791880762872160986204303181059280612148121950074026395914549543358866955867716593550950147154880297982194601273462979451370276765) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece32 : AllMasks (middle 0 3 region) 7 5 15872 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=73605585559039751018776641031349719979734317700526192882970085478607039442239693190101088063377360344205290349976876440940344970508189793632178717027059302676047192556902075585429164231741598080396552568322960737506020420487393721883687433302823138436520687809463550330813046078752217596872040866076159192597687379273553745253471866315423003917280872362999625699900695506201950655343447222232032887980850744211750121091841309985573162806082826086866590654918776867371154055332433615608946563739633156150716977535349810829882450089166687402772675101473871395057057674385788920037755599433367511159491425848089270618171454083913280582674932592736389409715320599667077912742391085776193211939648119132015740978332574047968888799573207943037790175507925122838639854648701498111293722776034981392499097310125709167488572274705154) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece33 : AllMasks (middle 0 3 region) 7 4 16000 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=22636782689746042094698383390606309580451058247450827180580619466683495659648517589716633815883697109943095782513243999872295138574009660220620775834084615243466663023297343445883089890508905185019506566976831153417051112395400729171471745214289538897236239488618688745005074262908165772936569723856065429689683056953045031276917098577368889369811716235165849890707567936736545997908644579059418713898952461568806515103755594261119723704345863459839792027734590171936106043066190128160600013751387702827119443608372812608546334409066407444666582826401579396066121762306053522687745816206295050406296137756760289349565928306737676106354829556236933565243004032805820415016373400287415416161669894703475129464100054770579576462930017115744501228590866236688073127965156854896565358143705050088164060245548025607846120611711424989451966866257109789196238250046885435922019981382529990027932830750739362309242488135772361912366122026287114220508297514892285151969619648503136849939423012981446940926633811922407279895861888463386366205420753671591541441773966993733667189648425304044782318268169640865635687978668608452564397224226882079005685799682016671073614782235146268863061069899787917889693410585071204415400475759451645491233666291106203006696295867341206805275499270923264776454945371938235380484958063731407600234930305582639206719239072225317137327341403694133663434653) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece34 : AllMasks (middle 0 3 region) 7 4 16128 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=15945836551933086026348366283996735699447530223641236565425216510259782071015779582338991842434197150551804132850205716684394617461231717939180267312589133307912808717932863164593476903185728787977347986135393856759007993836942784513034969291006383347464379018934846952983769570818220242970860247994453088540284884986319555661611386206374521580153342164966135721553120500882763284328956796475953257969207384454040857619572900345029616879260899460910563366970874978458409820253905061732646381989252852050047613866186609497207244412449874822096533215188579127054620904689092910084108825092669323062401275833553619668643145794746295906459359058728779295920187409981994148747332276813789640651133574706809687292375917196547830532517112098477374160589201159539851384430339190878806166359723976556895297751488757864766648800772788516442027259611530947570987168641642499591835720395697071626202371008858023794803642080218743182013331987424843425932631916707864549115288646002072189981448116849106365981498603128589051299032571035765395429174561379113738361077557771717120861883190502295269482883542337441115590683181850111290644225127585217835233823939588264570990409522539355509334134356480696671974262440983101944532400681195214070489297929504558182823665748008725923894753866686706199527784848031054421570813300543025962063352769950334815512469598468834991456005516003302854035357) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece35 : AllMasks (middle 0 3 region) 7 3 16256 :=
  mid_block (s:=target) (m:=0) (l:=3) (z:=22686537219308406272223162354387024263806073833142042230763818308644706643659932298279603280150794686352294931934086908748809509215175533852904488246768963978371115051608827093658241122094881358507009102909307132097344013007720801222466635369519926008311360857244968716044754255348954157010158240923083492061376710817003506112694552622946218989546615038752423563456178043438683510312003934639968779477470751985961306167084480275190934770285874664038646723998218736261228006425704922258984149720699341930224623835120894403970994491902436828824010866878758930083037219117073966106768248386623158152346960424962621129016558761888913007381314666921440740838763676919455185678498579522874000321530135727657815131927405068379709885416064460709930851370700115842859548426050642804952210977578697677525004012776376248904309429965247526388440081038067034700871372517385939060340285321719894864527735731861064307231054543079110007503773684421756610722356588523769813789548427763235268657645836674914312482816547619886470818458584012186438154829123861475179335994273919505272691802667025833667758132023669039060471188559621214537036762669468883553721239350225794103959839356627548814334449234445364600449540013495029069707298958043536753261204180489061151017482652231836914410615016764791752963547923787548126381152620494550999831977050235997341208824996369157842512875367635136939952684) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece36 : AllMasks (middle 65536 1 region) 11 10 0 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=2596816838677312648658834224982023556480178002360186119914610220816061407455415500448879458014257906107218217117159460946958195801387655516785036765598402341650201803376376346522176668067891354859999167975978602899908776123752960841571657305995266043592956369255077299558079265569314493502455601299120182586019362983633965229947921537714392280869092089191624962335654594287369893157075733759961211316170759225074094103531098210419) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece37 : AllMasks (middle 65536 1 region) 10 9 2048 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=862050338529877297105235464310845847382889585825029347555965150876884794247859591310037608192306681004827633357129401142093420955667364676287512677917465865286606804156840517670243682765479433481932830002139084121878558877796458768979518819541202297388164418454809179966365742744982114669077028884134635510985071668299290646904271430664418953197291653126819644422056663307015616927195201651) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece38 : AllMasks (middle 65536 1 region) 10 8 3072 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=111304771810165458027244537300806904974087319794870381523137897058115410168867036500828304542063796434683189395098544004749785307183576163559567056206287837653619848571056529513122929062289264482441774071211076916095658839766353782172190958016528391379586062142818147457895880817445340715896551600281398801060819728229304325704350659107595182190645085825338922472065402318467355077589878324847336482328920698052105512224844593524382678992644382701493847008058132587355480168756929599457935116990023158081037113182437458408037046691395630938521429907112791748631635579737725498676294821250678843947079196269882993547908020710958452573820147994383177207830968265059977539350983876771372397311453947078507978775604337724146019082562951801663209004294997515887856067289776054420081976589073423416888365337635253559756969488164446048764622887990519621221634119094649865384508726222287110822827752576089742494272053901908975081983039976999069675192606045505310283233976446593007601423011816230949675705797176954528757275597867548387978098372744522849419487982587038932463328027859661604115279814735900083638583251862174605778476558861150262580748416612502953548559956846441819804455518758782744571896560961321899868835308617386309123723561273731688264341523749573109262109476783337601812852619168250864944332930042561862161686940635643922113233085709618382462178100005097623884160124936767956892571870711705446506398910720591763281710789209269263123369169764418440670267981437681951890052303213199897410205929604524557645178582255414608608616027910379641235719793531299060309590520581033889467999250371523747912802861508833300486554490308915149451423624134577994475946014157668312762911012174746848087959746927474968599885056298458118784546261596187376999438057410596932414538893) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece39 : AllMasks (middle 65536 1 region) 10 9 4096 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=691475059224507661113144518475083818333042314743674535001393664190974779074120429212406375291830269901973181088880644485887448587006851782460861678622011157037390280913454790326743038327338951445417977481328793969725231330471528106862382203762430430595026494055762176077387421107079788736408784025305117554586455156305962458882746300713252338222993700456970247050480244265886184406522003571) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece40 : AllMasks (middle 65536 1 region) 10 8 5120 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=341060427359815303917016016421128875479926475645570129547243051113785758079160239766155888058700047427218827547533769715114384673699142205717069795532686885544507993149182854341324332886034557822558542375897776460266779886575444145353462818791735086656764913048184478428281013518083758532843538363900877598733247918562276938621155318381885424677038118172935208333516173507996216794836359864959713012319626843623204119422712299737862900471524601342859622638410794701547516742349289462822817524715692278386623330152576233575999102562442365480712104915355741573725534306814400390580296889771435799617462034855466785427656363788019791495129135016477101039135916876806481534276674190813258972181257122544293832019580567327622400812169549230756633302585407800552895116933667545396811122776306006245006792887425178887241038848385058229708129802458182094401373560819379906119151115646156454609316530639061563312510061238187660570020871024590992144398312255076446820929175709176632059212240449426983358021293176021908127462703935695272906765535757765148797116485741144658410318290262918556351429314247221141761335685882676599780431487121888803468862900828459900989668830458370092210381371020047899775372445924072423567418252397355794283980773200512662632676886982833448958582884359106839688240023574382273418782066159005760034696898281226036980285573978802431886838095375730967683276871688722457742233911674273667579300112519161916186071386826559154415037823536560678108764760284586751694354118790988824837479352072871502049989255511397089876356217837267893247909610204067786096283131460248497832448451872726351408848530456873653484684246640487066072218706842996508352864916847021452122772368707952310535331343766279951577567966585353364979210148154923328398267816594834735863503848597) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece41 : AllMasks (middle 65536 1 region) 10 8 6144 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=7525922108548955229813584487738923308220615215722340081054952095259613742765285970594842890719108753421843673573552684838955737075076192612882947722230726774355069124665628233512864886219897472016615920932074962059143539931011535239673795573902707038439079734132615733636814594755813429618967550194348496871364770812428920359131629927595057419342052127606281879249514650345852590889141062374056042201098428156282130644449620781062541264851648449677222651298970013851934218270271304863412799169111367317130090723939342416180745564136877435561715598355755079002747575815658357803769054259757035237857843485619288623918971652126246364892246805829872305615781127238605343208142117816648881525935322899311978445078119442619246254260178488296388226995616159583405479805377352753801973700279701035562213087046390842816756042183806685490581079560663120868197796966745027821529382344714052005600399080659448062222120796796475932083132730866895464783100635774924755409224942259343273405252925338797469742737294494646397541731908049039843452574214732488508209717336103128296446977634627378519055001126530634113428789978599557330340400642529747089223140040541900308247180366270242212895538218776403291076056458781792935372802852497678840952255254677162907875189597065067791229323146504847254317290809247680358293227622347589139587392346507245688255492807081052957172677764593717011291939209697337216312419989077416291943836245713959193177413086752747563907549815680718564367285613955969378659058068005958665011524734819683862453882526806600198028268088867665500474943284934993577670147813428384361740535812796751952664479839051890375222461255164919447067997139880846416510726140477475043691879247646027030135035369662191036641867099016414827091327993973471093515927418556264305853581) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece42 : AllMasks (middle 65536 1 region) 9 7 7168 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=39614585082048858948010160099528926199693911304160500471425791577832953375395326430494609919651591247986089101544942825856283218352909713936858504405046543517924242610874860118655709392776516227434712486643426836894430425165091199917450325255432873852857621974978573525177554729124050869303640521624427899441197919524531643500973438680654932875909449972709026833946306732140356145955151761695818096200136756845624770632689497318558843897542133671706042036659880048392587249003343296465361317993627361583299698312902641820085980693065340311618301052180501682288658122129463358205432549549532330819544252649801069919204833529885262576566156602811367690827783771965406071748694389161367133538559321768517358251132151963128967312520088015108977364405570591044480960533922024916481287794193676014623971835707933186895220769514343837892350906030030150526922099016147411648499275025156849009067206997314343969157948331938956317523001450302499420847140745137337890289207347138299464635734237410759969707169918840587549314784533736204367040135715462199548495667178955633152654866237546463204264710068661177884089614507746716445904641048892157772711458691232332972792384099265020301396148739404828782228824097654288927173693049394910525542310846947824476518785351983296986550331179662861444284534787798399200063657994899979053463531615774160954323740482729705917344339652068928391383451835253841279267612294777204154486162440) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece43 : AllMasks (middle 65536 1 region) 8 6 7680 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=303920066434119179267373864226120320541567824839211355902894368594350464969238439066686079355655189489380756455311187096691953234575210122871371618873290978095763518552202710633534495005542559365155027366500306560927993142855005151505155418388453777800921763188740924195413952618913920187714286839892881840224649302470351413909539272919590457112314782789071768393618833280290020816424372280623304925287803842495775773277848729200267666049057472314739604991949513227246943298597272163978549496444793084230483168178082920228163244838457340623055542358219081353039481818617372229373300787934611438860044274961456206583466447700677921639992728804485487760103538869699133742340951305368836068711080115525307430499797184179024238653588846306893136767720181909229781672840168522138171752937942909160722417088788894087952511882137732683228823522467557121911332777154517235941043232161306773321356791126903750275220493774749671616263157850806822155497166436572296666133096659998661613723222246599588879138990540382974641364878553532332560713315422680585926978944690554925726684092705181933787473468722047550341) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece44 : AllMasks (middle 65536 1 region) 7 5 7936 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=17144837294433912146658377256538892037689097817598780743476615054496436379946597720265309510996716531264921753796805748827595864657047932380756481328730571640739630405612251335991666117165330816860361541432745857633211044999806440079992051806240422024757303480693126042813516023574469018466747349020856641975155314739182489766338205942976630454376177209150711416109249925475542712105840101504104619061986309822975816310123669515565506738363813236816115125889836951186324806237198818785735251484506066413542171903296777444354502346199765870145576023863080009520980260767103850618350022837268379577160059689844743405935640625724804092071639375970739598509005776429403604898494890583365261888682421748873226508502419548879091767956606159429853579444281471851446642984321360971630466615980046313938404117192045313548982454256386) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece45 : AllMasks (middle 65536 1 region) 7 4 8064 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=16582850979355947107968133690426834962477323259182321113686109696646070589389705319508711718933142600980163327772080431502174463937908789619572443355431965045613797112669615946665667806430625089888028778670807314486874893615091015836791897858020509489999309578146144365627707410657184955427765029457841786505851423633301305946977443764147301648074644470678278513622067593834686348082889419770047625062125506588946938793262047625111082656888419927197804342097356156038445872110070527869480836621801915732126133513955331431395429731590474299082767210001474023947982551286397205208330574627129613706229135603396654178843098221422334994098996874066681817088625268490246467092448122335017072822993743752522636279406470816701902935950906216249717622521411965683184721209218970716217680742346372056106697667033783608665555335107626287235540452267076685338156578587985410865840895349060635020798827047168443217251850115377415967626754204251741109061575480710466492299354926834416956725132070463530528156388277305918147531502196391864494491964587307172397962844512457074670216877371240544218042413657521047978601193345064007822149185721437403677593838483428054562457213418736038154644706405511105142898014956672081450655815642929962074446304175893686889994680577104682952766596877408910982162020740438761886341675537193031523277732974751353834596919971943669270287397627244335408193931167) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece46 : AllMasks (middle 65536 1 region) 10 9 8192 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=734537350078720308500150496838607832615224071538245403359621047038086934254026038911064769620039499397188196827996810501338377544021314022857152183457484157116607736727663165604177225713919067990429303942528154819865184388990409004411855345096698255388771844806549949614605448597075451960938248663504563495592453896194794442639910570703667975797918301586940601532822536389397711939577276486087252103570167717041030573262743587312684278401363126188259065289839200963487330333246153982368173062355121557976252840177150286365077515607375487453567253994787304079242266150961267) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece47 : AllMasks (middle 65536 1 region) 10 8 9216 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=541537521607924071943956778714257216117194138952085236645182961378915188374044393802237100880061143178523258124668830220269383284052634129733607260001205213868934706850986258405779252007835714395315763017943499611498613578845804004666226923431318409212982042865221176205841946370567522177592833708093387120534812037660131659661976134853425839743609463741763878171375467408007932967379157252430768541464204188077311642413002694705975276700410533805766476321204071461056176427978237633981925449797995282542895390632747425627298928577143516539835646210737547403452942632337843739038132616949408541357627491419638205328473667140541624982846906079990824514193917400262951700437099986547561566104432560444551354159513839791544391339594123887454502508802847455762572196939440781158044748430672703120768146642675879314293432977021997297877159943042696798828600190632999617462153785452622003205116542660553023165684447071543674496671967660401502937105101192345969727367076164932833667473831942380465312776589047302315106011438874428260553796061676717556381648240729057340004564195627322249404535221764951972242515358012693017131279121166763534643398429456813722923078888988829168492187537497693673841265923566749226957880074125952036458607994594796178082813332047941869118317685872291497206621319580436134822644480518290878517886951371631048211385741397790431009998013579674898122160291909290105411873793753551820980657140473329839143075733017932810780092286648409524077760170530371557796193367011357611622117790870562027810260854870792883322815281291616770842751418278871858848968459957895225971210778632320373672025868955651839137575711518035379654406608738143808604580956862457370105470075455568643512455807300131149334210634493842955359622042501139003359017266617244231861387) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece48 : AllMasks (middle 65536 1 region) 10 8 10240 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=541537521607924071943956778714257270939209693320731382900373501932171982092157042608519432742157678309552476343095841807680498050601957096634995222703195489371065973551516329749733379309548961295145748002314572382318540671410857082870329479446635448593628786743004715726351133120591141172385271248166296793505530032157750702655602280954231749539197200649308793246358815406627418818759546471048641829114717163690133465215712257147622785000553222947656739793616472414250583676775392748443119191172312528308754771633737785565068694045691564097454367316688753367574259715912428467594684579760756731579508238469908998710851687570482015669524627097260052976580691426607591745752977880594945490719351315316758459876104288124778998532218839382853703589352473368445094355385091551436522546128819147321515257760345824859904929017510253802901486615900190611666783146167776003442973660854818029630175530200156045474633411428110536934859052127290253807315738808490539690360047052385673312917603753251806165584503842930544662303392053347418233154594782739943451848409792496401750305836709602049025096605369360108536844595277495829792308410478313100620225089093126411044854495010206876358805972387866619264658196768906004355692980664897462624596049817666135775699139789720934804880031964959035164843913919033111795640578578712481267549380942650750774691493847901402559769638765859524998997376996228430573757312561798418454693023929429193446148184866937873619505571928372807889839763409671684237604069603486947412039808947459258987056511443533745610070200025307161956946403327099610933583544721586851976038534326487436556403054228603448310834187145845930391982071815409459362689155189187991585674339467100032687523278985504011585215778197487922569231655254542403900036804780752735765643) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece49 : AllMasks (middle 65536 1 region) 9 7 11264 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=65957420885612146323349413084219429771883882957770578294216241694347054253463062361489172541447780917997730216660517232048580541945406285256951013105594454644099037450697984919627185379488593649429807813740590439340786161991699209004293533151571467380293641628285081164085895728967978475558011204619271326790015580274693345262643602054142627860249007089766196396277962144754571379511809283681230666370926097210788683026772898662434554240703198208454191568984413819829505286970572842064081206667759065357571300286762084186467641414993520326223965607872191917563957395919273429042195735414454505307847594705348978900525168036944442463842021116460661073099999288771866359599316140595338538547080919561754237912143432358071626730091478074617102758836220214409354863414832029610618125913972494480984380465274424469934435728969065450034449704676780465427574590527999176708536741572407110639836608801515874252162406987292708139171454779185527911540560922948919292819379377517533867475255933263485440194013665139615964809126558872626098939390137286140760070513007754229374790037436603485765099069492632741444678450322822054926018373002595966075484928788136567504154766162172517510425301694716597840353883364678022186586447328284179232663088215690845172508661802176220095653387422995130595086515933581463269243483277979000285673504449778338601353217439988736387561176630403786460454985211745638923858833140662029692783756296) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece50 : AllMasks (middle 65536 1 region) 8 6 11776 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=21868963984717799126282653840349308110629304282536847376287675860315634571979248497265347852911623116533103871488682364955381707663873908012147490128936468148781994356718710631448615889589799186183554806951349295057861975702089063620161770974916177160569547262845078812279322870042812845521606509701023285230887885202427941085217271126887672665611104748570565892971115370980523560368309142691350348601004864466302576825507785383424754903376549574675553740059735588668884596236958917193404806251979726912511708384899549702354863087887389266420432071943108858952708444507351023742637866546877367026739087743156084400883094123668342403875361629634713666312318609848104206211107733256721787312861782286196842160671109484615573062107362986474731276204919860188380744276533937095036346260006162195862693352015272281495679436438692606249575302953114576435799902129024046396472674283370185243608931755743240198294590889321986793567195939409295963614263531901699325164352130775725608827200256520419451055431004896562044779898563371413015161255370752245058929979853875887999647366161177496852398856861746660229) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece51 : AllMasks (middle 65536 1 region) 7 5 12032 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=19738865318902133289085141131383602694239098597793808496973633993683809951919950312268569778696152367779889069782053765562863587838939618091349417992919448185984837028600917566765333915205093009629987941796418836151628593811828414867963778101616123281423940615327425515793971813276231811627503156696924706587789398001572438665291262155672720697872237197418364905342436291883875936383298582883433535206192478996316401641450835231011692314497526315172696481323498861964828611253239272598389225850130458513176209745590560761442240690384121885823588964934046121297404172345938022179398240242954937234540904977411053109491679583937315161893126032702325818014211813204068667598305789069281904930044484152603436056975801214742802933491101248442718737957211350595827293265627669350031939445295044287848380036738226802875422632772354) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece52 : AllMasks (middle 65536 1 region) 7 4 12160 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=1544347056164005115992580188504360177050508327293275700410747610208026761826051116459822562159841114200799157975189811673508374284026727788431805068225364117484609320065100531339084364038484926805403959847034100057261262600045942927563844857588180826593717281164296728826823942264100532269667785977360960840988820133342170785221001119849607129188668751711000497017574849481347262746713159879824364778960513064238314563825726994846645982272664939451032363543383991758222368446852571725011557629311140680277010605861810572844707676760716388231998970643888149268953826652225631056604403626949907395595475463912585567567551794684994312804026196158460568524846377018328214609969283740340032086727207729274469811360966167329723258829216904662790033013214121598007422222076185008980830517817846115858891645116885009027810783929621737928408516371043301886049812969708750769409071613893902158100838913965278737164275828177979243727807313659681115787542104019106637013956744977078298877619848800246583556921985990622105532313944331300170108910748616760416372557104505743187964794859376766488037083818909935935196276694026650740519401929520566593125257820942655211437749493545867113726926696334486245029055686251700183364380166528772639729954919984697722725278740687120605002771846482289247779428090883623595797968862968366243261479259974879690997565004510386924181583957109444852945192863) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece53 : AllMasks (middle 65536 1 region) 10 8 12288 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=541537521607924071943956778714257325761225247689377529155564042485471009154816819969036667447907601391327502273341015481178330150639353511223712177834412946124054800635236271114354960928454706026120027312202289917449227391617342229509277942019534308275497386845216406322292095629238750746646575310322110441625163881275709569493123766622055492045407238960422565133243084613948144485106026332895895677293815327743917619559353323006522587440436040233170543478754931078638797283194615713417710547939781714795187093440936715042716910829561300078780469627082047073253722266554041996961656352007075999568543076590721443045017864379936796270646421862046304802528888595677020863038080063972604385583323368837055817311821922815964440776318571236371944805661109489557565759255824416813474907838231180909396036919115816358555288367875808572719250834313869735202311722433069920272166686559913803835551103500526250845151516137231499159170682077837033166184702927241468457534290146296145384725077947913339927834431662497665851194498004147013240610832277001027812459593654033082966818664990849998350455615379456771749975133329860787081414888174533213534992699297668284127443846459719917675033453300711337916641488173136894794217009905906259975933613162465105212107099025935053283009097298425154975332850255604767699013265421262083525170608564858756262445230846543189940535451066910266638829259449690387906353689386232532928403732745252826086914355583619053809568843436419610787694272392076111449639544183291226206631313200276308052761780739442782846759403480555951681776489506859546507996460262547935488215010384894535218215696070549922843022029081086910434224454597396266024651796186723731640132619092302210988852985634069901088386323402503221029380778840608824024005422691154815812747) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece54 : AllMasks (middle 65536 1 region) 9 7 13312 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=65957420885612146323349413084219436449018170865916880782212082093709581377376247587038139413330396014266619201532128144025640497192060949364842318264436990006878821017666122960481725727543954252183186659645178900519502338323985389686270597248592462161516004728181498921451741725061629326365254629135458960012356251997813188613471985997876783534598370840048246063768920868812514158779492991206306450275343408593138021634609238130600463643554526967068090819375488989978365067182775880115333575753283264563684647037205987412316979494394875256375317997531978327912782769603258532766289130860646749576275284513240700222890009077577312218998242038729071643952969251793044755032879016125712372651367887865532000095518086022775645474015241100694286138795511443892730159089122253457662389372373720610841248107053271861139229793510289043137447167044441598675898925379703098589317863913020726556296756594886855264715688118534712950669553041436958599042926721469326680869209970692690706077353915958536658526019725047271268061762951597907139262360462778304667910472461144034230600639320262191135655586327743027316846071407199467712349478426024332765883968313695258354263265845666815568833582658442693390441212851383193191059345127243605240511700930900291271530257465633264535777435534530973459059515996320663574413380931995838373257858447953450835119887560677048870433145679989253312807361419225602484318353719519850350769275912) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece55 : AllMasks (middle 65536 1 region) 8 6 13824 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=349903423755484786020522461445588965192196005148057640476304297646353301569577729284709010643257838404876114007772868831908623875535035278439586927825929851630976529177654869845149544654904428881879191254389566198369552139638314526440410408552389187862296501288983727639947009309833095519890765239711933240528870684309323202303979266416544721401238637983405862637808389780430042352237985604183533832641718098164653286832568180105333144180514365819096473200591611214508876608244489135093517429981186938791898629396696927162211074067813834638152610200860269386727444080835081148706068096370639679064892499169362491896049554631067572889712326465799268463031421571689142858642708871820363996984475603186182544639670411518592765626535359367769674629608637631559438384930824267010441091606632251589780387687304754921420099018349072480364407369152549739189516882240437528405542345735292379590738979996249606187403101488720538890430693655313959777710692097078433560513240021784858121666749740335373104734186571262933425598271183998441890185366921553503527563349736595829383150479339631237563127524618308617093) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece56 : AllMasks (middle 65536 1 region) 7 5 14080 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=19738865318902133289085141131383604692483620104320841246414447811472582186381088418242585916297893594755912446588391657903075599607046654976010455495872525278186920212049406966040463595401425320084142907871282238457985499371494302621498472790196999808535538812962398445939186906531769220338827649045346763042571403895209188004104585522003901277213227454259757771483225762185097188694673216094967332923507039356273113574118502031697043508977987808784306053941506111506342287446892621683144282143688852198072473068939905004356198287045326254640122997658935904973291051787185367552793159511470078648753825910380206583271287874661297216446284636460480604740048939506744257918003270217096078441391407207665514684528260405456277490907600770678571523317380719775579350057189027745999050391006009799830110920168965973132937241232130) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece57 : AllMasks (middle 65536 1 region) 7 4 14208 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=24130422752562579937384065445380551729869602410043133674124191625924731113185295150364035324404122645653087380171650625434581028231135544294626026276379977167171253134564604623461286913120967737689607162236037917134778096107733654566025522167727081056823163858370536462718569777448905833510315280782957713078796563977417806170773993981397710924507122228360717521388522912255259092137743519024377254659764340395207171421838115906960330458561186265721769069948557929013701374778802871768639288991539626854520783062673739629120253391704064512022384344391182025283609817225142136786215176977714727332944442566381136233642623287501297965539022268346830524557495146557786689852786743866650163685108982993817267591535894451969284319028910752329490739417806809033773109415899029445344345676745009196120642580496290867167829377650077685058702146175222368222766888641884901914027559387695606393382133101478642461951670350739799813390541843989724028669768013191468556318815688184988223692068912549547374374856184796583821464178019849254171986629854275223845907348416363177232572859084182106514618907614969317440155914006021706803604296221527632108897691912505328502845265521528960064978090170913932923083183396287660097458628670866011977926612308686207762961854502379734841759409983355229577562005166596131617091109362653181873113739355694258359992036424949290255340916306188643552135069) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece58 : AllMasks (middle 65536 1 region) 9 7 14336 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=65957420885612146323349413532314333077309618787487738625300281589580347399533731793404322127901210345223387987530275064385556089953627473124214540772750805465842279031538035544119806136541984871523335494603518637903928256105999267293715865236045295318402420095770391338127517221803600505815390782276775684269995703350542914813539496863851217870379225952899257196771290529968212347654188212057544284802537328701126387042337604273842583537488901472867651454446536761094526917716514226376973553562965238268898195710704319406922444350836616472734702609819676308505936971158524752743544627701541742512693201891335405919851299055956708462142962939207878434157156937770771549911463644357444880051761670785462513251917927322435031558598349216101595302265024826235810533972204472126926995250431614741336130669958682941416796921571270706020832936320791390445728411649155825652868969669282155778180556004549321058817432970583947838404951681115304225987589337992184639539424587311532648456276949893953693617720889940783613219965662627608123004617875208987973794483271029778488253503361745167711998203481860386614080121162872690904886816587991015378433109005976503203962539750582874122814077420064034030595455893382221294911954299619556806565453913451200809100084846737293459407620340169099429519386111196127447396117296947077560867649589574157553782031325956174197539665556537196683133291188875676378791204879210812133868766216) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece59 : AllMasks (middle 65536 1 region) 8 6 14848 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=87475855938871196505130596938572218350819886133483189054756133408522865068880263631428870086093621345829686249629538281139000278618733615882057580177761304481521713984313805556586795494689492920416913208591798803869060075324446534937111589938291457957660480049520047398577580240218842174080819034582958969336154327468888862037048275464026646357755091529652088407256861647675200756684236405079797330930054479167617322037734005178615608504466904371325746122255648590301524128129570489173157026167687578506183851729078238013304402267228100751709124859955591583847993097213151671631486870264509360271105885154027095126786237971768334595845324126934976501603814583306345113373429169745640710407853609221503747612924060166971181550327855455993271076072978767234226177303221783954186454155885406612370081621730174861745243705878775351036579794372621280514153343212959452581817996066609316357720282631184209702401721550342919029493549318628494136275994088133897770865112190711138930213626992128558651734159718462193400749649337869457845743690888499382084589902590890979220632106324094280768683788003989193605) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece60 : AllMasks (middle 65536 1 region) 7 5 15104 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=19738865318902133289085128391891156596183192239120021093308761456470624101665454213169127025744254573691263556726431047572451663929627374309503148744157630250702581401832982503485948026760320721695611536426873488174414245766300859261744613562751449565968337752352706644713358842287919914961444822817795612179005386797828199537548435525047109762856375809348697807539356958920737849630396571749934589126780290194571912771000715911015789416090402075200784075206212006930938764135866846706617158336683297573503587605484316865184948278795891040731505360658113422373087108716680400484285276605609615550089279298844124086605690552421341122992196149765741425316858207272153124953484712418816114544897898051143880916233817719874206325562479566578299455847364419535394498379027610982768545223129708053367819109092359431318073777521410) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece61 : AllMasks (middle 65536 1 region) 7 4 15232 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=64775231098132967269381838862082470193671314114344167328846528586249777251496438897398856212058250210888703460906821038890293999370584771439192952053180667525910227713999976075605082249337525804729514645079180335641540534436503583862119110515264220519591502439761472466748925993898511958034868378671883359434233360002085438379105225720619780900074756796513852092382702810566752578493651242382316141480287927495992781740323244737533276494898411723939617386100626557442192470213000005288972391428238558188744836041976987115946918574397400708084673085014440007745822494808280928914570909346495741995584736343333597680454022189029614885719063012797403654208995540635199650672805809558618638410446776509353418604071781747159587879935606874227733859100150505695253554073497273948279361011464422865770937482211865212667604602309235698936950665914957843961639170561967528305450241732576863445268332207659968337232758141941273593761347511640647571327572560441078996958229671240795947217887883754089775603366673080420054958559923659879951836029354297151923164310223648079101590016155621564405420843849745789174373602529385920050184055994370541097894024980286548249047999384102515493483253888285482482008367132518985625506893919884685928365525659382383480758822793677557324726987514657465169250202644246408864973775155355380927517265246356747007417453582285052910323278672873957678319517) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece62 : AllMasks (middle 65536 1 region) 8 6 15360 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=21868963984717798498144782107001393505179169317678926577038686828069149194346282213228419728531203300136099386089594105074005332372852321878594283999229654054800987673070452559751823635828285111127353695922499040069567524893022588729103972671203775189957588099177214805593599976597147654022981318462473007978995662845817610917078822470724381886861627611629104951439549645242335622388434265384873150302627767141781758447236485593129088006199977154516785488635211169412186155242398484944069955473784847353018714866337926090463946062464248925932574054642075665545626541180026456041766801100151497237734002147592158141864440502873377159761070146049111471828071167057163366171384874782886439229025420945581391272188995188478372759669750974919114669806527111349702568933310685868770615645021082550082737663361283845491982251277785453160290258628222536206759519872295090031777988822954773698094708674694376119587346406507153113404647938101799199158433184974904973368575514058825290581228180822417573088695428367519806158821205765714778155134797826312336172557439261233121205311617454796064087259654403588997) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece63 : AllMasks (middle 65536 1 region) 7 5 15616 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=19738865318902132722129651597419552481951926862572241342040495248782553759207417811079680958030719266842367595044008647118302325012575474322337700547530081587495272725394194437084945307545452164163053304895902214056281375922399061803709069465975407863459888234839357282926140712158504833489695327894651526198671627684842755901042933035567668587026281219319560109003454220283862870436570094194616957343535935807444363520603056886496289620582404709936794474207202261044200048917706452146014575460204154411856448190760340339694363548439444917562264110591063529785656219003264532436217991874030414472066657046933296272765008664042996235239821670514942052508070246647865376334912272867313656828116432484536592907336610755861228992473397450979855503077977247219637503245566381944541278599357842397367349780464621896644881389126402) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece64 : AllMasks (middle 65536 1 region) 7 4 15744 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=5400163832903216097922074579443688929105653145183219841865201619591066428515075324710263669202025269476982716470672001733436223415140863579376102848260643351499485706981969988083696680297817130436556818298929746577420395322855508127404349883720933241751974568164064114342046790641021097338719386226216457384230872301896324197425735271563138534428092090508229696128131747702439913583782835928327572502444771892310491493354771442658720038086085306040283413502107874218234745545997163026374297135512754778888237429231454647865862127478887431768795188787642575804115968222754121596368644094934124678386966523834226578248310651417291289488614045132941936528755900208461565059708322012923783215178347478775665426414177074962836446101152730319700151591891242280796841456342776223113094400228685586082804382660842511587903141861673651047701134592255345535189272880034737645726362148757171956797135335477715539044327879454719415585841949922841504262440351369724151459836770390565373604312077996544168166010438159814991597553807813383592866281414406027974886425759245103672383848042574843770053905948364931658179318571501885615372077985204953568561321303923809474671851347896085805283768162872020241833678338504864020644129477906195216028332138754229061100089017237724217598940686964464389122426782948580888319996277331107899252107042138933190574242026845143762322690572390868739199797155) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece65 : AllMasks (middle 65536 1 region) 7 5 15872 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=19738865300182589302211699256061712213139527480437771680665794362847422447404002459885458521364004784754761122492694843101102271765243024652900490823436852722046872962465293689057477131682634528314386087518555603188182674704823454241998415949894047703096645017692604122462155441842265792140423438390336013068424269816185436098713390952316390622661840212898181228809000235827491340302348725456910781519365896324019146838591421810665092944613106906728043170811938251437592471674598608714474393626634792579972576211598488787638944013013045442741399694965129506724348219080217397785246954419069240353389143453074594786072490788513759977858257461305494947974818407051024433373780124180453081941475586491792362742064710017601973739482192719944339787572053791179195081147371100632158684662679090638409639716273896158954171600667394) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece66 : AllMasks (middle 65536 1 region) 7 4 16000 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=24278490042002102372848583229697580028921271258109731560983445586129651392494348013313493690563107487891278908050827015906580027615963906680019425262000161527457209169909778625485606992592755475640082970695947476150935806265675197869101430331168825403822722603145279800873273639883513875732147148761628605472831740932918770700427613944294064944458903440491646779270888619137582335449912951544503455564417464305690182159706204023935878464947209782556971513391358582348997693942323774174918145279737201725947317317070091632535094181474580002889762061760188834967438763285393572579629116435294775400817583835219256908629926088608457113833024822675956159523639285759353859938257595755799877404903077000314730331773968078602533958365426042272846848069149431019104260787741645003830851963961615411282100870509218502577172692295185921684781440558978267136626890708569899556253185010595809776065860648076133769088260997843808769224955235711274948957933374167345551737792651026432299893808894346594320180492014906732118780891637595909808859031868923051246040978100811222891474814045471567291009032517064938416627013313131016417402277455717781071245737971844224940501743084261905129535823852450349832952085124103498174208142485191738869818116696844693550094173509803226724996788045600093483310269882572916329256007258016610253686109124828003567039371801661269762305440832464214206384029) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece67 : AllMasks (middle 65536 1 region) 7 4 16128 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=71145374920468668869758365193795761804633784591839430159509399625361698434976388254451261396985225793515391347403510432141678078796901876187422957971370238291695164402418940209764036616478360289277905925498595759822205482913319187681440455018248606617104033614076726750943611385897120245172261463210327505810126125213686606043833054818232795233108688265289866918253295907354062239531511037813271265077298229122203842688049615776843086653250667352770583492295416129102372063619415828644616794472635124858210846655219317725433184504574062518865887817400131268964716280682530180572270311258145639225633794441799725681265909639673062183674493806038229640126877786177197206640862296071763420399737852997753324783230983876751856163527872742920103542046354157541217111771783805346233464970248318535126632678263493540339699068470279427555425575440670677888187118424700286911491318709188181476212065961760180750675489657747474811960103089148027061776514945781738454333881542164098251895875140829174479711557179628760278967743830597151222048711074044219421355859052025969512726336284703937346943086575227079474255073386956845082302910950900367093903256993402488917286914714125772123370735658308482111311048680899263591210062376430242003528542344205750156254864388606414019568227528720380328774258079607254940110733299184530832585391084356701200254159856299754747137744182732989388490653) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece68 : AllMasks (middle 65536 1 region) 7 3 16256 :=
  mid_block (s:=target) (m:=65536) (l:=1) (z:=18263959428760451188556658969671819549610805938226991866529752818222330769830428329715639806928733812211599042829247293061467137039973722790829917017453051735373775913793614297021104827837659794207829939560706463572050218140336397428378456127701489956482118703459654019237614528899220621912267494124815210606760540509686702470562424511580900578137348707699166125674859751335744070613995613729161917180713978147998677584124918813584954117900911788227344174849589619473294210785018294002669594917547657732961156073481477061762172604349206145869083344425417194837550269999967132432919108685385194046065334220513694726934204344437336625894199161684232570408159366445738494260826214235693478525084590573445773997137317027076352434199190086316726121838459294084285518370186764304807373252041438167240974684187701124413288399851628325226192123734354242686323309842933818111588242993480142815148453964849991640451363569210894789420205657343037997502417219310844965258025531147378548754474120872363956114170181410082224646019725944224125980645251341860548574101133797716991215382316209100850683356400686555819197960524429671877838740412489955091564246931346323986621394463584795981224431704761961465462955374745093481992217381789941841730937871227819954759372776454202812856005848343453033075346172347290622763216880946777721404068108641832864162860283394189417261801741336127690928818736) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece69 : AllMasks (middle 131072 2 region) 13 10 0 :=
  mid_block (s:=target) (m:=131072) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece70 : AllMasks (middle 131072 2 region) 12 9 8192 :=
  mid_block (s:=target) (m:=131072) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece71 : AllMasks (middle 131072 2 region) 11 8 12288 :=
  mid_block (s:=target) (m:=131072) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece72 : AllMasks (middle 131072 2 region) 10 7 14336 :=
  mid_block (s:=target) (m:=131072) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece73 : AllMasks (middle 131072 2 region) 10 6 15360 :=
  mid_block (s:=target) (m:=131072) (l:=2) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece74 : AllMasks (middle 196608 0 region) 13 10 0 :=
  mid_block (s:=target) (m:=196608) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece75 : AllMasks (middle 196608 0 region) 12 9 8192 :=
  mid_block (s:=target) (m:=196608) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece76 : AllMasks (middle 196608 0 region) 11 8 12288 :=
  mid_block (s:=target) (m:=196608) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece77 : AllMasks (middle 196608 0 region) 10 7 14336 :=
  mid_block (s:=target) (m:=196608) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
private theorem piece78 : AllMasks (middle 196608 0 region) 10 6 15360 :=
  mid_block (s:=target) (m:=196608) (l:=0) (z:=0) (L:=144000000) (U:=563000000) mesh enough (by decide) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 40000000 in
theorem total : AllMasks (closeHalf 18 (Selected region)) 18 12 0 :=
  (split_masks (split_masks (assemble (Q:=region) (m:=0) (l:=3) (a:=2) (c:=12) (by decide +kernel) (split_masks (split_masks (split_masks piece0
 (split_masks piece1
 (split_masks piece2
 piece3)))
 (split_masks (split_masks piece4
 piece5)
 (split_masks (split_masks piece6
 piece7)
 (split_masks piece8
 (split_masks piece9
 (split_masks piece10
 piece11))))))
 (split_masks (split_masks (split_masks piece12
 piece13)
 (split_masks piece14
 (split_masks piece15
 (split_masks piece16
 (split_masks piece17
 piece18)))))
 (split_masks (split_masks (split_masks piece19
 piece20)
 (split_masks piece21
 (split_masks piece22
 (split_masks piece23
 piece24))))
 (split_masks (split_masks piece25
 (split_masks piece26
 (split_masks piece27
 piece28)))
 (split_masks (split_masks piece29
 (split_masks piece30
 piece31))
 (split_masks (split_masks piece32
 piece33)
 (split_masks piece34
 piece35))))))))
 (assemble (Q:=region) (m:=65536) (l:=1) (a:=1) (c:=11) (by decide +kernel) (split_masks (split_masks (split_masks piece36
 (split_masks piece37
 piece38))
 (split_masks (split_masks piece39
 piece40)
 (split_masks piece41
 (split_masks piece42
 (split_masks piece43
 (split_masks piece44
 piece45))))))
 (split_masks (split_masks (split_masks piece46
 piece47)
 (split_masks piece48
 (split_masks piece49
 (split_masks piece50
 (split_masks piece51
 piece52)))))
 (split_masks (split_masks piece53
 (split_masks piece54
 (split_masks piece55
 (split_masks piece56
 piece57))))
 (split_masks (split_masks piece58
 (split_masks piece59
 (split_masks piece60
 piece61)))
 (split_masks (split_masks piece62
 (split_masks piece63
 piece64))
 (split_masks (split_masks piece65
 piece66)
 (split_masks piece67
 piece68)))))))))
 (split_masks (assemble (Q:=region) (m:=131072) (l:=2) (a:=1) (c:=11) (by decide +kernel) (split_masks piece69
 (split_masks piece70
 (split_masks piece71
 (split_masks piece72
 piece73)))))
 (assemble (Q:=region) (m:=196608) (l:=0) (a:=0) (c:=10) (by decide +kernel) (split_masks piece74
 (split_masks piece75
 (split_masks piece76
 (split_masks piece77
 piece78)))))))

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
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3_H2_R1.H4 := by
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
  have t1 : pair1 m = false := Bool.eq_false_iff.mpr (fun eq => c1 (e1.mp eq))
  have pass : qualifies m = true := by
    simp [qualifies,t0,t1]
  have done := result m hm pass
  dsimp only [region,Plan.goal,target] at done
  exact done _ _ (by omega) (by omega) (by omega) (by omega)
