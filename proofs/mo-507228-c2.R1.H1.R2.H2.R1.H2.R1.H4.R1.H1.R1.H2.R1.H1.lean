import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Scott Patterson with OpenAI Codex. The adjacent-pair correction comes
-- from Section 12e of the Sun manuscript. Each right pair sum occupies
-- one 1024-bit field. A legal left coefficient translates all fields.
namespace SunPatch


def mix : List ℕ → ℕ → ℕ
 | [], _ => 0
 | x::xs, m => (m <<< x) ||| mix xs m

def good (G A : ℕ) (xs : List ℕ) : Bool :=
  xs.all fun x => (0 < x) && x < A && G % x == 0 && G % (A-x) == 0

def field (m i : ℕ) := (m >>> (1024*i)) % (2^1024)

def checkM (G U p r m : ℕ) (xs : List (List ℕ)) (q : ℕ) : Bool :=
  match xs with
  | [] => decide (U < 12+p+2*q)
  | x::more => (good G (12+p+2*q+5-r) x &&
      field m q == (mix x 1 <<< (394-q))) && checkM G U p r m more (q+1)

structure Atlas where
  r : ℕ
  m : ℕ

structure Row where
  e : Atlas
  xs : List ℕ

def combine (D : ℕ) : List Row → ℕ
 | [] => 0
 | r::rs => (((mix r.xs r.e.m <<< (5*D)) >>> (r.e.r * D))) ||| combine D rs

def fill : ℕ → ℕ → ℕ
 | 0, Z => Z
 | n+1, Z => let v := fill n Z; v ||| (v <<< (1024*2^n))

def need (a p D : ℕ) : ℕ :=
  let R := a + p + 12
  let l := (R + 1 - D) / 2
  (2^((R + D)/2 + 1 - l) - 1) <<< (394+l)

def checkD (U a p D : ℕ) (rs : List Row) : Bool :=
  let target := fill 8 (need a p D) % 2^(1024*((U-12-p)/2+1))
  (combine D rs &&& target) == target

def allD (U M a p : ℕ) (rs : List Row) : Bool :=
  (List.range (M-1)).all (fun i => checkD U a p (i+2) rs)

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

def AtlasOK (G U p : ℕ) (e : Atlas) : Prop :=
  e.r ≤ 10 ∧ ∀ q t : ℕ, 12+p+2*q ≤ U → t < 1024 →
    e.m.testBit (1024*q+t) = true →
    ∃ y v : ℕ, Allowed G y ∧ Allowed G v ∧ y+v+e.r=12+p+2*q+5 ∧ v+394=t+q

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlasSound {G U p r m : ℕ} {xs : List (List ℕ)} {i q t : ℕ}
    (h : checkM G U p r m xs i = true) (lr : r ≤ 10) (hu : U ≤ 310)
    (lo : i ≤ q) (hi : 12+p+2*q ≤ U) (ht : t < 1024)
    (hm : m.testBit (1024*q+t) = true) :
    ∃ y v : ℕ, Allowed G y ∧ Allowed G v ∧ y+v+r=12+p+2*q+5 ∧ v+394=t+q := by
  induction xs generalizing i with
  | nil => simp [checkM] at h; omega
  | cons a as ih =>
    simp only [checkM,Bool.and_eq_true,beq_iff_eq] at h
    by_cases e : i = q
    · subst i
      have hf : (field m q).testBit t = true := by
        rw [field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,hm,decide_eq_true ht]; rfl
      rw [h.1.2,Nat.testBit_shiftLeft] at hf
      obtain ⟨hle,hf⟩ := (Bool.and_eq_true _ _).mp hf
      have hl := of_decide_eq_true hle
      obtain ⟨v,hv,u,eu,bs⟩ := splitBit hf
      have ev : u=0 := by
        have h1 : ((2:ℕ)^0).testBit u = true := by simpa using bs
        rw [Nat.testBit_two_pow] at h1
        exact (of_decide_eq_true h1).symm
      obtain ⟨y,hy,hv,ey⟩ := valid h.1.1 hv
      exact ⟨y,v,hy,hv,by omega,by omega⟩
    · exact ih h.2 (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem mkAtlas {G U p : ℕ} {e : Atlas} (xs : List (List ℕ))
    (h : checkM G U p e.r e.m xs 0 = true) (lr : e.r ≤ 10) (hu : U ≤ 310) :
    AtlasOK G U p e :=
  ⟨lr,fun _ _ hi ht hm => atlasSound h lr hu (Nat.zero_le _) hi ht hm⟩

def RowOK (G U p a : ℕ) (r : Row) : Prop :=
  AtlasOK G U p r.e ∧ good G (a+r.e.r-5) r.xs = true

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem witness {G U p a b D z q : ℕ} {rs : List Row}
    (ok : ∀ r ∈ rs, RowOK G U p a r)
    (ha : 12 ≤ a) (au : a ≤ U) (hu : U ≤ 310) (hp : p ≤ 1)
    (be : b = 12+p+2*q) (bu : b ≤ U) (du : D ≤ 14)
    (zl : a+b ≤ 2*z+D) (zu : 2*z ≤ a+b+D)
    (h : (combine D rs).testBit (1024*q+(z+394-q)) = true) :
    ∃ w x y t : ℕ, Allowed G w ∧ Allowed G x ∧ Allowed G y ∧ Allowed G t ∧
      w+x+y+t=a+b ∧ x+D*(y+t)+t=D*b+z := by
  induction rs with
  | nil => simp [combine] at h
  | cons r rs ih =>
    rw [combine, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨⟨lr,validM⟩,vr⟩ := ok r (by simp)
      rw [Nat.testBit_shiftRight,Nat.testBit_shiftLeft] at h
      obtain ⟨l,h⟩ := (Bool.and_eq_true _ _).mp h
      have hl := of_decide_eq_true l
      obtain ⟨x,hx,v,ev,hv⟩ := splitBit h
      obtain ⟨w,hw,hx,ew⟩ := valid vr hx
      have rd := Nat.mul_le_mul_right D lr
      have v₀ : 1024*q ≤ v := by omega
      have v₁ : v-1024*q < 1024 := by omega
      have bits : r.e.m.testBit (1024*q+(v-1024*q)) = true := by
        rwa [Nat.add_sub_of_le v₀]
      obtain ⟨y,t,hy,ht,ey,et⟩ := validM q _ (by omega) v₁ bits
      refine ⟨w,x,y,t,hw,hx,hy,ht,by omega,?_⟩
      have qz : x+t+5*D = z+r.e.r*D := by omega
      have key := congrArg (D * ·) (show y+t+r.e.r=b+5 by omega)
      linarith
    · exact ih (fun j hj => ok j (List.mem_cons_of_mem _ hj)) h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem inflate {n q z m : ℕ} (hq : q < 2^n) (h : m.testBit z = true) :
    (fill n m).testBit (1024*q+z) = true := by
  induction n generalizing q with
  | zero =>
    have : q=0 := by rw [pow_zero] at hq; omega
    simpa [this,fill] using h
  | succ n ih =>
    rw [pow_succ] at hq
    rw [fill,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : q < 2^n
    · exact Or.inl (ih e)
    right
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true]
    refine ⟨decide_eq_true (by omega),?_⟩
    rw [show 1024*q+z-1024*2^n=1024*(q-2^n)+z by omega]
    exact ih (by omega)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem coverSound {U p a b D z q : ℕ} {rs : List Row}
    (ha : 12 ≤ a) (au : a ≤ U) (hu : U ≤ 310) (hp : p ≤ 1)
    (be : b = 12+p+2*q) (bu : b ≤ U) (du : D ≤ 14)
    (zl : a+b ≤ 2*z+D) (zu : 2*z ≤ a+b+D)
    (h : checkD U a p D rs = true) :
    (combine D rs).testBit (1024*q+(z+394-q)) = true := by
  have base : (need a p D).testBit (z+394-q) = true := by
    unfold need
    dsimp only
    rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  have filled := inflate (n:=8) (q:=q) (by change q < 256; omega) base
  unfold checkD at h
  dsimp only at h
  have e := congrArg (fun x : ℕ => x.testBit (1024*q+(z+394-q))) (eq_of_beq h)
  have lim : 1024*q+(z+394-q) < 1024*((U-12-p)/2+1) := by omega
  rw [Nat.testBit_and,Nat.testBit_mod_two_pow,filled,decide_eq_true lim] at e
  simpa using e

def Done (G U M a p : ℕ) : Prop :=
  ∀ b D z q : ℕ, 12 ≤ a → a ≤ U → p ≤ 1 → b = 12+p+2*q → b ≤ U →
    2 ≤ D → D ≤ M → a+b ≤ 2*z+D → 2*z ≤ a+b+D →
    ∃ w x y t : ℕ, Allowed G w ∧ Allowed G x ∧ Allowed G y ∧ Allowed G t ∧
      w+x+y+t=a+b ∧ x+D*(y+t)+t=D*b+z

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem finish {U M G p a : ℕ} {rs : List Row}
    (hu : U ≤ 310) (hM : M ≤ 14)
    (ok : ∀ r ∈ rs, RowOK G U p a r)
    (h : allD U M a p rs = true) : Done G U M a p := by
  intro b D z q ha au hp be bu dl du zl zu
  have t := List.all_eq_true.mp h (D-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel dl] at t
  exact witness ok ha au hu hp be bu (by omega) zl zu
    (coverSound ha au hu hp be bu (by omega) zl zu t)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem consOK {G U p a : ℕ} {rs : List Row} {r : Row}
    (x : AtlasOK G U p r.e) (y : good G (a+r.e.r-5) r.xs = true)
    (h : ∀ v ∈ rs, RowOK G U p a v) : ∀ v ∈ r::rs, RowOK G U p a v := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hm
  · exact ⟨x,y⟩
  · exact h v hm

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem nilOK {G U p a : ℕ} : ∀ v ∈ ([] : List Row), RowOK G U p a v := by simp

def Run (G U M l : ℕ) : Prop :=
  ∀ a, l ≤ a → a ≤ U → Done G U M a 0 ∧ Done G U M a 1

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem join {G U M l : ℕ} (a : Done G U M l 0) (b : Done G U M l 1)
    (rest : Run G U M (l+1)) : Run G U M l := by
  intro i lo hi
  rcases lo.eq_or_lt with rfl|h
  · exact ⟨a,b⟩
  · exact rest i h hi

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem closeRun {G U M : ℕ} : Run G U M (U+1) := by
  intro a ha hb
  omega

def Patch (G U M : ℕ) : Prop :=
  ∀ D : ℤ, 2 ≤ D → D ≤ M →
    ∀ a b z : ℤ, 12 ≤ a → a ≤ U → 12 ≤ b → b ≤ U →
      -D ≤ 2*z-(a+b) → 2*z-(a+b) ≤ D →
      ∃ w x y t : ℕ, (0 < w ∧ w ∣ G) ∧ (0 < x ∧ x ∣ G) ∧
        (0 < y ∧ y ∣ G) ∧ (0 < t ∧ t ∣ G) ∧
        (w : ℤ)+x+y+t = a+b ∧ (x : ℤ)+D*(y+t)+t = D*b+z

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem result {G F U M : ℕ} (h : Run G U M 12) (hd : G ∣ F) (hm : M ≤ 14) :
    Patch F U M := by
  intro D dl du a b z al au bl bu low high
  let q := (b.toNat-12)/2
  let p := (b.toNat-12)%2
  have hp : p ≤ 1 := by unfold p; omega
  have be : b.toNat=12+p+2*q := by unfold p q; omega
  have ab := h a.toNat (by omega) (by omega)
  have ok : Done G U M a.toNat p := by
    rcases (show p=0 ∨ p=1 by omega) with e|e
    · exact e.symm ▸ ab.1
    · exact e.symm ▸ ab.2
  obtain ⟨w,x,y,t,hw,hx,hy,ht,em,ez⟩ :=
    ok b.toNat D.toNat z.toNat q (by omega) (by omega) hp be
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine ⟨w,x,y,t,⟨hw.1,hw.2.trans hd⟩,⟨hx.1,hx.2.trans hd⟩,
          ⟨hy.1,hy.2.trans hd⟩,⟨ht.1,ht.2.trans hd⟩,by omega,?_⟩
  have e := congrArg (Nat.cast : ℕ → ℤ) ez
  simp only [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (show 0 ≤ D by omega),
    Int.toNat_of_nonneg (show 0 ≤ b by omega),Int.toNat_of_nonneg (show 0 ≤ z by omega)] at e
  exact e
def p10 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9]
theorem o10 : good 3113510400 10 p10 = true := by decide +kernel
def p11 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
theorem o11 : good 3113510400 11 p11 = true := by decide +kernel
def p12 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
theorem o12 : good 3113510400 12 p12 = true := by decide +kernel
def p13 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
theorem o13 : good 3113510400 13 p13 = true := by decide +kernel
def p14 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
theorem o14 : good 3113510400 14 p14 = true := by decide +kernel
def p15 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
theorem o15 : good 3113510400 15 p15 = true := by decide +kernel
def p16 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
theorem o16 : good 3113510400 16 p16 = true := by decide +kernel
def p17 : List ℕ := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
theorem o17 : good 3113510400 17 p17 = true := by decide +kernel
def p18 : List ℕ := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
theorem o18 : good 3113510400 18 p18 = true := by decide +kernel
def p19 : List ℕ := [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18]
theorem o19 : good 3113510400 19 p19 = true := by decide +kernel
def p20 : List ℕ := [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18]
theorem o20 : good 3113510400 20 p20 = true := by decide +kernel
def p21 : List ℕ := [1, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20]
theorem o21 : good 3113510400 21 p21 = true := by decide +kernel
def p22 : List ℕ := [1, 2, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21]
theorem o22 : good 3113510400 22 p22 = true := by decide +kernel
def p23 : List ℕ := [1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22]
theorem o23 : good 3113510400 23 p23 = true := by decide +kernel
def p24 : List ℕ := [2, 3, 4, 6, 8, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22]
theorem o24 : good 3113510400 24 p24 = true := by decide +kernel
def p25 : List ℕ := [1, 3, 4, 5, 7, 9, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24]
theorem o25 : good 3113510400 25 p25 = true := by decide +kernel
def p26 : List ℕ := [1, 2, 4, 5, 6, 8, 10, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25]
theorem o26 : good 3113510400 26 p26 = true := by decide +kernel
def p27 : List ℕ := [1, 2, 3, 5, 6, 7, 9, 11, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26]
theorem o27 : good 3113510400 27 p27 = true := by decide +kernel
def p28 : List ℕ := [1, 2, 3, 4, 6, 7, 8, 10, 12, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27]
theorem o28 : good 3113510400 28 p28 = true := by decide +kernel
def p29 : List ℕ := [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28]
theorem o29 : good 3113510400 29 p29 = true := by decide +kernel
def p30 : List ℕ := [2, 3, 4, 5, 6, 8, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28]
theorem o30 : good 3113510400 30 p30 = true := by decide +kernel
def p31 : List ℕ := [1, 3, 4, 5, 6, 7, 9, 10, 11, 13, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30]
theorem o31 : good 3113510400 31 p31 = true := by decide +kernel
def p32 : List ℕ := [2, 4, 5, 6, 7, 8, 10, 11, 12, 14, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30]
theorem o32 : good 3113510400 32 p32 = true := by decide +kernel
def p33 : List ℕ := [1, 3, 5, 6, 7, 8, 9, 11, 12, 13, 15, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32]
theorem o33 : good 3113510400 33 p33 = true := by decide +kernel
def p34 : List ℕ := [1, 2, 4, 6, 7, 8, 9, 10, 12, 13, 14, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33]
theorem o34 : good 3113510400 34 p34 = true := by decide +kernel
def p35 : List ℕ := [2, 3, 5, 7, 8, 9, 10, 11, 13, 14, 15, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33]
theorem o35 : good 3113510400 35 p35 = true := by decide +kernel
def p36 : List ℕ := [1, 3, 4, 6, 8, 9, 10, 11, 12, 14, 15, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 35]
theorem o36 : good 3113510400 36 p36 = true := by decide +kernel
def p37 : List ℕ := [1, 2, 4, 5, 7, 9, 10, 11, 12, 13, 15, 16, 21, 22, 24, 25, 26, 27, 28, 30, 32, 33, 35, 36]
theorem o37 : good 3113510400 37 p37 = true := by decide +kernel
def p38 : List ℕ := [2, 3, 5, 6, 8, 10, 11, 12, 13, 14, 16, 18, 20, 22, 24, 25, 26, 27, 28, 30, 32, 33, 35, 36]
theorem o38 : good 3113510400 38 p38 = true := by decide +kernel
def p39 : List ℕ := [3, 4, 6, 7, 9, 11, 12, 13, 14, 15, 18, 21, 24, 25, 26, 27, 28, 30, 32, 33, 35, 36]
theorem o39 : good 3113510400 39 p39 = true := by decide +kernel
def p40 : List ℕ := [1, 4, 5, 7, 8, 10, 12, 13, 14, 15, 16, 18, 20, 22, 24, 25, 26, 27, 28, 30, 32, 33, 35, 36, 39]
theorem o40 : good 3113510400 40 p40 = true := by decide +kernel
def p41 : List ℕ := [1, 2, 5, 6, 8, 9, 11, 13, 14, 15, 16, 20, 21, 25, 26, 27, 28, 30, 32, 33, 35, 36, 39, 40]
theorem o41 : good 3113510400 41 p41 = true := by decide +kernel
def p42 : List ℕ := [2, 3, 6, 7, 9, 10, 12, 14, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 35, 36, 39, 40]
theorem o42 : good 3113510400 42 p42 = true := by decide +kernel
def p43 : List ℕ := [1, 3, 4, 7, 8, 10, 11, 13, 15, 16, 18, 21, 22, 25, 27, 28, 30, 32, 33, 35, 36, 39, 40, 42]
theorem o43 : good 3113510400 43 p43 = true := by decide +kernel
def p44 : List ℕ := [2, 4, 5, 8, 9, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 33, 35, 36, 39, 40, 42]
theorem o44 : good 3113510400 44 p44 = true := by decide +kernel
def p45 : List ℕ := [1, 3, 5, 6, 9, 10, 12, 13, 15, 18, 20, 21, 24, 25, 27, 30, 32, 33, 35, 36, 39, 40, 42, 44]
theorem o45 : good 3113510400 45 p45 = true := by decide +kernel
def p46 : List ℕ := [1, 2, 4, 6, 7, 10, 11, 13, 14, 16, 18, 20, 21, 22, 24, 25, 26, 28, 30, 32, 33, 35, 36, 39, 40, 42, 44, 45]
theorem o46 : good 3113510400 46 p46 = true := by decide +kernel
def p47 : List ℕ := [2, 3, 5, 7, 8, 11, 12, 14, 15, 20, 21, 22, 25, 26, 27, 32, 33, 35, 36, 39, 40, 42, 44, 45]
theorem o47 : good 3113510400 47 p47 = true := by decide +kernel
def p48 : List ℕ := [3, 4, 6, 8, 9, 12, 13, 15, 16, 18, 20, 21, 22, 24, 26, 27, 28, 30, 32, 33, 35, 36, 39, 40, 42, 44, 45]
theorem o48 : good 3113510400 48 p48 = true := by decide +kernel
def p49 : List ℕ := [1, 4, 5, 7, 9, 10, 13, 14, 16, 21, 22, 24, 25, 27, 28, 33, 35, 36, 39, 40, 42, 44, 45, 48]
theorem o49 : good 3113510400 49 p49 = true := by decide +kernel
def p50 : List ℕ := [2, 5, 6, 8, 10, 11, 14, 15, 18, 20, 22, 24, 25, 26, 28, 30, 32, 35, 36, 39, 40, 42, 44, 45, 48]
theorem o50 : good 3113510400 50 p50 = true := by decide +kernel
def p51 : List ℕ := [1, 3, 6, 7, 9, 11, 12, 15, 16, 18, 21, 24, 25, 26, 27, 30, 33, 35, 36, 39, 40, 42, 44, 45, 48, 50]
theorem o51 : good 3113510400 51 p51 = true := by decide +kernel
def p52 : List ℕ := [2, 4, 7, 8, 10, 12, 13, 16, 20, 22, 24, 25, 26, 27, 28, 30, 32, 36, 39, 40, 42, 44, 45, 48, 50]
theorem o52 : good 3113510400 52 p52 = true := by decide +kernel
def p53 : List ℕ := [1, 3, 5, 8, 9, 11, 13, 14, 18, 20, 21, 25, 26, 27, 28, 32, 33, 35, 39, 40, 42, 44, 45, 48, 50, 52]
theorem o53 : good 3113510400 53 p53 = true := by decide +kernel
def p54 : List ℕ := [2, 4, 6, 9, 10, 12, 14, 15, 18, 21, 22, 24, 26, 27, 28, 30, 32, 33, 36, 39, 40, 42, 44, 45, 48, 50, 52]
theorem o54 : good 3113510400 54 p54 = true := by decide +kernel
def p55 : List ℕ := [1, 3, 5, 7, 10, 11, 13, 15, 16, 20, 22, 25, 27, 28, 30, 33, 35, 39, 40, 42, 44, 45, 48, 50, 52, 54]
theorem o55 : good 3113510400 55 p55 = true := by decide +kernel
def p56 : List ℕ := [1, 2, 4, 6, 8, 11, 12, 14, 16, 20, 21, 24, 26, 28, 30, 32, 35, 36, 40, 42, 44, 45, 48, 50, 52, 54, 55]
theorem o56 : good 3113510400 56 p56 = true := by decide +kernel
def p57 : List ℕ := [1, 2, 3, 5, 7, 9, 12, 13, 15, 18, 21, 22, 24, 25, 27, 30, 32, 33, 35, 36, 39, 42, 44, 45, 48, 50, 52, 54, 55, 56]
theorem o57 : good 3113510400 57 p57 = true := by decide +kernel
def p58 : List ℕ := [2, 3, 4, 6, 8, 10, 13, 14, 16, 18, 22, 25, 26, 28, 30, 32, 33, 36, 40, 42, 44, 45, 48, 50, 52, 54, 55, 56]
theorem o58 : good 3113510400 58 p58 = true := by decide +kernel
def p59 : List ℕ := [3, 4, 5, 7, 9, 11, 14, 15, 20, 24, 26, 27, 32, 33, 35, 39, 44, 45, 48, 50, 52, 54, 55, 56]
theorem o59 : good 3113510400 59 p59 = true := by decide +kernel
def p60 : List ℕ := [4, 5, 6, 8, 10, 12, 15, 16, 18, 20, 21, 24, 25, 27, 28, 30, 32, 33, 35, 36, 39, 40, 42, 44, 45, 48, 50, 52, 54, 55, 56]
theorem o60 : good 3113510400 60 p60 = true := by decide +kernel
def p61 : List ℕ := [1, 5, 6, 7, 9, 11, 13, 16, 21, 22, 25, 26, 28, 33, 35, 36, 39, 40, 45, 48, 50, 52, 54, 55, 56, 60]
theorem o61 : good 3113510400 61 p61 = true := by decide +kernel
def p62 : List ℕ := [2, 6, 7, 8, 10, 12, 14, 18, 20, 22, 26, 27, 30, 32, 35, 36, 40, 42, 44, 48, 50, 52, 54, 55, 56, 60]
theorem o62 : good 3113510400 62 p62 = true := by decide +kernel
def p63 : List ℕ := [3, 7, 8, 9, 11, 13, 15, 18, 21, 24, 27, 28, 30, 33, 35, 36, 39, 42, 45, 48, 50, 52, 54, 55, 56, 60]
theorem o63 : good 3113510400 63 p63 = true := by decide +kernel
def p64 : List ℕ := [1, 4, 8, 9, 10, 12, 14, 16, 20, 22, 24, 25, 28, 32, 36, 39, 40, 42, 44, 48, 50, 52, 54, 55, 56, 60, 63]
theorem o64 : good 3113510400 64 p64 = true := by decide +kernel
def p65 : List ℕ := [1, 2, 5, 9, 10, 11, 13, 15, 20, 21, 25, 26, 30, 32, 33, 35, 39, 40, 44, 45, 50, 52, 54, 55, 56, 60, 63, 64]
theorem o65 : good 3113510400 65 p65 = true := by decide +kernel
def p66 : List ℕ := [1, 2, 3, 6, 10, 11, 12, 14, 16, 18, 21, 22, 24, 26, 27, 30, 33, 36, 39, 40, 42, 44, 45, 48, 50, 52, 54, 55, 56, 60, 63, 64, 65]
theorem o66 : good 3113510400 66 p66 = true := by decide +kernel
def p67 : List ℕ := [1, 2, 3, 4, 7, 11, 12, 13, 15, 22, 25, 27, 28, 32, 35, 39, 40, 42, 45, 52, 54, 55, 56, 60, 63, 64, 65, 66]
theorem o67 : good 3113510400 67 p67 = true := by decide +kernel
def p68 : List ℕ := [2, 3, 4, 5, 8, 12, 13, 14, 16, 18, 20, 24, 26, 28, 32, 33, 35, 36, 40, 42, 44, 48, 50, 52, 54, 55, 56, 60, 63, 64, 65, 66]
theorem o68 : good 3113510400 68 p68 = true := by decide +kernel
def p69 : List ℕ := [3, 4, 5, 6, 9, 13, 14, 15, 21, 24, 25, 27, 30, 33, 36, 39, 42, 44, 45, 48, 54, 55, 56, 60, 63, 64, 65, 66]
theorem o69 : good 3113510400 69 p69 = true := by decide +kernel
def p70 : List ℕ := [4, 5, 6, 7, 10, 14, 15, 16, 18, 20, 22, 25, 26, 28, 30, 35, 40, 42, 44, 45, 48, 50, 52, 54, 55, 56, 60, 63, 64, 65, 66]
theorem o70 : good 3113510400 70 p70 = true := by decide +kernel
def p71 : List ℕ := [1, 5, 6, 7, 8, 11, 15, 16, 21, 26, 27, 32, 35, 36, 39, 44, 45, 50, 55, 56, 60, 63, 64, 65, 66, 70]
theorem o71 : good 3113510400 71 p71 = true := by decide +kernel
def p72 : List ℕ := [2, 6, 7, 8, 9, 12, 16, 18, 20, 22, 24, 27, 28, 30, 32, 33, 36, 39, 40, 42, 44, 45, 48, 50, 52, 54, 56, 60, 63, 64, 65, 66, 70]
theorem o72 : good 3113510400 72 p72 = true := by decide +kernel
def p73 : List ℕ := [1, 3, 7, 8, 9, 10, 13, 18, 21, 25, 28, 33, 40, 45, 48, 52, 55, 60, 63, 64, 65, 66, 70, 72]
theorem o73 : good 3113510400 73 p73 = true := by decide +kernel
def p74 : List ℕ := [2, 4, 8, 9, 10, 11, 14, 18, 20, 22, 24, 26, 30, 32, 35, 39, 42, 44, 48, 50, 52, 54, 56, 60, 63, 64, 65, 66, 70, 72]
theorem o74 : good 3113510400 74 p74 = true := by decide +kernel
def p75 : List ℕ := [3, 5, 9, 10, 11, 12, 15, 20, 21, 25, 27, 30, 33, 35, 36, 39, 40, 42, 45, 48, 50, 54, 55, 60, 63, 64, 65, 66, 70, 72]
theorem o75 : good 3113510400 75 p75 = true := by decide +kernel
def p76 : List ℕ := [1, 4, 6, 10, 11, 12, 13, 16, 20, 21, 22, 24, 26, 28, 32, 36, 40, 44, 48, 50, 52, 54, 55, 56, 60, 63, 64, 65, 66, 70, 72, 75]
theorem o76 : good 3113510400 76 p76 = true := by decide +kernel
def p77 : List ℕ := [2, 5, 7, 11, 12, 13, 14, 21, 22, 25, 27, 32, 33, 35, 42, 44, 45, 50, 52, 55, 56, 63, 64, 65, 66, 70, 72, 75]
theorem o77 : good 3113510400 77 p77 = true := by decide +kernel
def p78 : List ℕ := [1, 3, 6, 8, 12, 13, 14, 15, 18, 22, 24, 26, 28, 30, 33, 36, 39, 42, 45, 48, 50, 52, 54, 56, 60, 63, 64, 65, 66, 70, 72, 75, 77]
theorem o78 : good 3113510400 78 p78 = true := by decide +kernel
def p79 : List ℕ := [1, 2, 4, 7, 9, 13, 14, 15, 16, 24, 25, 27, 35, 39, 40, 44, 52, 54, 55, 63, 64, 65, 66, 70, 72, 75, 77, 78]
theorem o79 : good 3113510400 79 p79 = true := by decide +kernel
def p80 : List ℕ := [2, 3, 5, 8, 10, 14, 15, 16, 20, 24, 25, 26, 28, 30, 32, 35, 36, 40, 44, 45, 48, 50, 52, 54, 55, 56, 60, 64, 65, 66, 70, 72, 75, 77, 78]
theorem o80 : good 3113510400 80 p80 = true := by decide +kernel
def p81 : List ℕ := [1, 3, 4, 6, 9, 11, 15, 16, 18, 21, 25, 26, 27, 33, 36, 39, 42, 45, 48, 54, 55, 56, 60, 63, 65, 66, 70, 72, 75, 77, 78, 80]
theorem o81 : good 3113510400 81 p81 = true := by decide +kernel
def p82 : List ℕ := [1, 2, 4, 5, 7, 10, 12, 16, 18, 22, 26, 27, 28, 30, 32, 40, 42, 50, 52, 54, 55, 56, 60, 64, 66, 70, 72, 75, 77, 78, 80, 81]
theorem o82 : good 3113510400 82 p82 = true := by decide +kernel
def p83 : List ℕ := [2, 3, 5, 6, 8, 11, 13, 18, 20, 27, 28, 33, 35, 39, 44, 48, 50, 55, 56, 63, 65, 70, 72, 75, 77, 78, 80, 81]
theorem o83 : good 3113510400 83 p83 = true := by decide +kernel
def p84 : List ℕ := [3, 4, 6, 7, 9, 12, 14, 18, 20, 21, 24, 28, 30, 32, 36, 39, 40, 42, 44, 45, 48, 52, 54, 56, 60, 63, 64, 66, 70, 72, 75, 77, 78, 80, 81]
theorem o84 : good 3113510400 84 p84 = true := by decide +kernel
def p85 : List ℕ := [1, 4, 5, 7, 8, 10, 13, 15, 20, 21, 22, 25, 30, 33, 35, 40, 45, 50, 52, 55, 60, 63, 64, 65, 70, 72, 75, 77, 78, 80, 81, 84]
theorem o85 : good 3113510400 85 p85 = true := by decide +kernel
def p86 : List ℕ := [2, 5, 6, 8, 9, 11, 14, 16, 20, 21, 22, 26, 30, 32, 36, 42, 44, 50, 54, 56, 60, 64, 65, 66, 70, 72, 75, 77, 78, 80, 81, 84]
theorem o86 : good 3113510400 86 p86 = true := by decide +kernel
def p87 : List ℕ := [3, 6, 7, 9, 10, 12, 15, 21, 22, 24, 27, 32, 33, 35, 39, 42, 45, 48, 52, 54, 55, 60, 63, 65, 66, 72, 75, 77, 78, 80, 81, 84]
theorem o87 : good 3113510400 87 p87 = true := by decide +kernel
def p88 : List ℕ := [4, 7, 8, 10, 11, 13, 16, 18, 22, 24, 25, 28, 32, 33, 36, 40, 44, 48, 52, 55, 56, 60, 63, 64, 66, 70, 72, 75, 77, 78, 80, 81, 84]
theorem o88 : good 3113510400 88 p88 = true := by decide +kernel
def p89 : List ℕ := [1, 5, 8, 9, 11, 12, 14, 24, 25, 26, 33, 35, 39, 44, 45, 50, 54, 56, 63, 64, 65, 75, 77, 78, 80, 81, 84, 88]
theorem o89 : good 3113510400 89 p89 = true := by decide +kernel
def p90 : List ℕ := [2, 6, 9, 10, 12, 13, 15, 18, 20, 24, 25, 26, 27, 30, 35, 36, 40, 42, 45, 48, 50, 54, 55, 60, 63, 64, 65, 66, 70, 72, 75, 77, 78, 80, 81, 84, 88]
theorem o90 : good 3113510400 90 p90 = true := by decide +kernel
def p91 : List ℕ := [1, 3, 7, 10, 11, 13, 14, 16, 21, 25, 26, 27, 28, 35, 36, 39, 52, 55, 56, 63, 64, 65, 66, 70, 75, 77, 78, 80, 81, 84, 88, 90]
theorem o91 : good 3113510400 91 p91 = true := by decide +kernel
def p92 : List ℕ := [1, 2, 4, 8, 11, 12, 14, 15, 20, 22, 26, 27, 28, 32, 36, 40, 42, 44, 48, 50, 52, 56, 60, 64, 65, 66, 70, 72, 77, 78, 80, 81, 84, 88, 90, 91]
theorem o92 : good 3113510400 92 p92 = true := by decide +kernel
def p93 : List ℕ := [2, 3, 5, 9, 12, 13, 15, 16, 18, 21, 27, 28, 30, 33, 39, 45, 48, 54, 60, 63, 65, 66, 72, 75, 77, 78, 80, 81, 84, 88, 90, 91]
theorem o93 : good 3113510400 93 p93 = true := by decide +kernel
def p94 : List ℕ := [3, 4, 6, 10, 13, 14, 16, 22, 24, 28, 30, 39, 40, 42, 44, 50, 52, 54, 55, 64, 66, 70, 72, 78, 80, 81, 84, 88, 90, 91]
theorem o94 : good 3113510400 94 p94 = true := by decide +kernel
def p95 : List ℕ := [4, 5, 7, 11, 14, 15, 18, 20, 25, 30, 32, 35, 39, 40, 45, 50, 55, 56, 60, 63, 65, 70, 75, 77, 80, 81, 84, 88, 90, 91]
theorem o95 : good 3113510400 95 p95 = true := by decide +kernel
def p96 : List ℕ := [5, 6, 8, 12, 15, 16, 18, 21, 24, 26, 30, 32, 33, 36, 40, 42, 44, 48, 52, 54, 56, 60, 63, 64, 66, 70, 72, 75, 78, 80, 81, 84, 88, 90, 91]
theorem o96 : good 3113510400 96 p96 = true := by decide +kernel
def p97 : List ℕ := [1, 6, 7, 9, 13, 16, 20, 22, 25, 27, 32, 33, 42, 45, 52, 55, 64, 65, 70, 72, 75, 77, 81, 84, 88, 90, 91, 96]
theorem o97 : good 3113510400 97 p97 = true := by decide +kernel
def p98 : List ℕ := [2, 7, 8, 10, 14, 18, 20, 21, 26, 28, 32, 33, 35, 42, 44, 48, 50, 54, 56, 63, 65, 66, 70, 72, 77, 78, 80, 84, 88, 90, 91, 96]
theorem o98 : good 3113510400 98 p98 = true := by decide +kernel
def p99 : List ℕ := [3, 8, 9, 11, 15, 18, 21, 22, 24, 27, 33, 35, 36, 39, 44, 45, 54, 55, 60, 63, 64, 66, 72, 75, 77, 78, 81, 84, 88, 90, 91, 96]
theorem o99 : good 3113510400 99 p99 = true := by decide +kernel
def p100 : List ℕ := [1, 4, 9, 10, 12, 16, 20, 22, 25, 28, 30, 35, 36, 40, 44, 45, 48, 50, 52, 55, 56, 60, 64, 65, 70, 72, 75, 78, 80, 84, 88, 90, 91, 96, 99]
theorem o100 : good 3113510400 100 p100 = true := by decide +kernel
def p101 : List ℕ := [1, 2, 5, 10, 11, 13, 20, 21, 24, 26, 35, 36, 45, 56, 65, 66, 75, 77, 80, 81, 88, 90, 91, 96, 99, 100]
theorem o101 : good 3113510400 101 p101 = true := by decide +kernel
def p102 : List ℕ := [2, 3, 6, 11, 12, 14, 18, 21, 22, 24, 25, 27, 30, 32, 36, 39, 42, 48, 50, 52, 54, 60, 63, 66, 70, 72, 75, 77, 78, 80, 81, 84, 88, 90, 91, 96, 99, 100]
theorem o102 : good 3113510400 102 p102 = true := by decide +kernel
def p103 : List ℕ := [3, 4, 7, 12, 13, 15, 22, 25, 26, 28, 33, 39, 40, 48, 55, 63, 64, 70, 75, 77, 78, 81, 88, 90, 91, 96, 99, 100]
theorem o103 : good 3113510400 103 p103 = true := by decide +kernel
def p104 : List ℕ := [4, 5, 8, 13, 14, 16, 20, 24, 26, 27, 32, 39, 40, 44, 48, 50, 52, 54, 56, 60, 64, 65, 72, 77, 78, 80, 84, 88, 90, 91, 96, 99, 100]
theorem o104 : good 3113510400 104 p104 = true := by decide +kernel
def p105 : List ℕ := [1, 5, 6, 9, 14, 15, 21, 24, 25, 27, 28, 30, 33, 35, 39, 40, 42, 45, 50, 55, 60, 63, 65, 66, 70, 72, 75, 77, 78, 80, 81, 84, 90, 91, 96, 99, 100, 104]
theorem o105 : good 3113510400 105 p105 = true := by decide +kernel
def p106 : List ℕ := [1, 2, 6, 7, 10, 15, 16, 18, 22, 25, 26, 28, 36, 40, 42, 50, 52, 54, 56, 64, 66, 70, 78, 80, 81, 84, 88, 90, 91, 96, 99, 100, 104, 105]
theorem o106 : good 3113510400 106 p106 = true := by decide +kernel
def p107 : List ℕ := [2, 3, 7, 8, 11, 16, 26, 27, 30, 32, 35, 42, 44, 52, 55, 63, 65, 72, 75, 77, 80, 81, 91, 96, 99, 100, 104, 105]
theorem o107 : good 3113510400 107 p107 = true := by decide +kernel
def p108 : List ℕ := [3, 4, 8, 9, 12, 18, 20, 24, 27, 28, 30, 33, 36, 42, 44, 45, 48, 52, 54, 56, 60, 63, 64, 66, 72, 75, 78, 80, 81, 84, 88, 90, 96, 99, 100, 104, 105]
theorem o108 : good 3113510400 108 p108 = true := by decide +kernel
def p109 : List ℕ := [1, 4, 5, 9, 10, 13, 18, 21, 25, 28, 32, 39, 44, 45, 54, 55, 64, 65, 70, 77, 81, 84, 88, 91, 96, 99, 100, 104, 105, 108]
theorem o109 : good 3113510400 109 p109 = true := by decide +kernel
def p110 : List ℕ := [2, 5, 6, 10, 11, 14, 20, 22, 26, 30, 32, 33, 35, 40, 44, 45, 50, 54, 55, 56, 60, 65, 66, 70, 75, 77, 78, 80, 84, 88, 90, 96, 99, 100, 104, 105, 108]
theorem o110 : good 3113510400 110 p110 = true := by decide +kernel
def p111 : List ℕ := [1, 3, 6, 7, 11, 12, 15, 20, 21, 27, 30, 33, 36, 39, 45, 48, 55, 56, 63, 66, 72, 75, 78, 81, 84, 90, 91, 96, 99, 100, 104, 105, 108, 110]
theorem o111 : good 3113510400 111 p111 = true := by decide +kernel
def p112 : List ℕ := [2, 4, 7, 8, 12, 13, 16, 21, 22, 24, 28, 32, 35, 40, 42, 48, 52, 56, 60, 64, 70, 72, 77, 80, 84, 88, 90, 91, 96, 99, 100, 104, 105, 108, 110]
theorem o112 : good 3113510400 112 p112 = true := by decide +kernel
def p113 : List ℕ := [1, 3, 5, 8, 9, 13, 14, 22, 25, 32, 33, 35, 36, 48, 50, 63, 65, 77, 78, 80, 81, 88, 91, 99, 100, 104, 105, 108, 110, 112]
theorem o113 : good 3113510400 113 p113 = true := by decide +kernel
def p114 : List ℕ := [2, 4, 6, 9, 10, 14, 15, 18, 24, 26, 30, 33, 36, 39, 42, 44, 48, 50, 54, 60, 64, 66, 70, 72, 75, 78, 81, 84, 88, 90, 96, 99, 100, 104, 105, 108, 110, 112]
theorem o114 : good 3113510400 114 p114 = true := by decide +kernel
def p115 : List ℕ := [3, 5, 7, 10, 11, 15, 16, 24, 25, 27, 35, 40, 45, 50, 52, 55, 60, 63, 65, 70, 75, 80, 88, 90, 91, 99, 100, 104, 105, 108, 110, 112]
theorem o115 : good 3113510400 115 p115 = true := by decide +kernel
def p116 : List ℕ := [4, 6, 8, 11, 12, 16, 20, 25, 26, 28, 32, 35, 36, 39, 44, 50, 52, 56, 60, 64, 66, 72, 77, 80, 81, 84, 88, 90, 91, 96, 100, 104, 105, 108, 110, 112]
theorem o116 : good 3113510400 116 p116 = true := by decide +kernel
def p117 : List ℕ := [5, 7, 9, 12, 13, 18, 21, 26, 27, 33, 36, 39, 40, 42, 45, 52, 54, 63, 65, 72, 75, 77, 78, 81, 84, 90, 91, 96, 99, 104, 105, 108, 110, 112]
theorem o117 : good 3113510400 117 p117 = true := by decide +kernel
def p118 : List ℕ := [1, 6, 8, 10, 13, 14, 18, 22, 27, 28, 30, 40, 48, 52, 54, 55, 63, 64, 66, 70, 78, 88, 90, 91, 96, 100, 104, 105, 108, 110, 112, 117]
theorem o118 : good 3113510400 118 p118 = true := by decide +kernel
def p119 : List ℕ := [2, 7, 9, 11, 14, 15, 20, 28, 35, 39, 42, 44, 54, 55, 56, 63, 64, 65, 75, 77, 80, 84, 91, 99, 104, 105, 108, 110, 112, 117]
theorem o119 : good 3113510400 119 p119 = true := by decide +kernel
def p120 : List ℕ := [3, 8, 10, 12, 15, 16, 20, 21, 24, 30, 32, 36, 39, 40, 42, 45, 48, 50, 54, 55, 56, 60, 64, 65, 66, 70, 72, 75, 78, 80, 81, 84, 88, 90, 96, 99, 100, 104, 105, 108, 110, 112, 117]
theorem o120 : good 3113510400 120 p120 = true := by decide +kernel
def p121 : List ℕ := [1, 4, 9, 11, 13, 16, 21, 22, 25, 30, 33, 40, 44, 55, 56, 65, 66, 77, 81, 88, 91, 96, 99, 100, 105, 108, 110, 112, 117, 120]
theorem o121 : good 3113510400 121 p121 = true := by decide +kernel
def p122 : List ℕ := [2, 5, 10, 12, 14, 18, 22, 26, 32, 42, 44, 45, 50, 52, 56, 66, 70, 72, 77, 78, 80, 90, 96, 100, 104, 108, 110, 112, 117, 120]
theorem o122 : good 3113510400 122 p122 = true := by decide +kernel
def p123 : List ℕ := [3, 6, 11, 13, 15, 18, 24, 27, 32, 33, 35, 39, 42, 45, 48, 60, 63, 75, 78, 81, 84, 88, 90, 91, 96, 99, 105, 108, 110, 112, 117, 120]
theorem o123 : good 3113510400 123 p123 = true := by decide +kernel
def p124 : List ℕ := [4, 7, 12, 14, 16, 20, 24, 25, 28, 33, 36, 40, 44, 52, 54, 60, 64, 70, 72, 80, 84, 88, 91, 96, 99, 100, 104, 108, 110, 112, 117, 120]
theorem o124 : good 3113510400 124 p124 = true := by decide +kernel
def p125 : List ℕ := [5, 8, 13, 15, 20, 21, 25, 26, 35, 44, 45, 48, 50, 55, 60, 65, 70, 75, 77, 80, 81, 90, 99, 100, 104, 105, 110, 112, 117, 120]
theorem o125 : good 3113510400 125 p125 = true := by decide +kernel
def p126 : List ℕ := [6, 9, 14, 16, 18, 21, 22, 26, 27, 30, 35, 36, 42, 45, 48, 54, 56, 60, 63, 66, 70, 72, 78, 81, 84, 90, 91, 96, 99, 100, 104, 105, 108, 110, 112, 117, 120]
theorem o126 : good 3113510400 126 p126 = true := by decide +kernel
def p127 : List ℕ := [1, 7, 10, 15, 22, 27, 28, 36, 39, 50, 52, 55, 63, 64, 72, 75, 77, 88, 91, 99, 100, 105, 112, 117, 120, 126]
theorem o127 : good 3113510400 127 p127 = true := by decide +kernel
def p128 : List ℕ := [2, 8, 11, 16, 18, 20, 24, 28, 32, 40, 44, 48, 50, 56, 63, 64, 65, 72, 78, 80, 84, 88, 96, 100, 104, 108, 110, 112, 117, 120, 126]
theorem o128 : good 3113510400 128 p128 = true := by decide +kernel
def p129 : List ℕ := [1, 3, 9, 12, 21, 24, 25, 30, 33, 39, 45, 48, 52, 54, 63, 64, 65, 66, 75, 77, 81, 84, 90, 96, 99, 104, 105, 108, 117, 120, 126, 128]
theorem o129 : good 3113510400 129 p129 = true := by decide +kernel
def p130 : List ℕ := [2, 4, 10, 13, 18, 20, 22, 25, 26, 30, 39, 40, 42, 50, 52, 55, 60, 64, 65, 66, 70, 75, 78, 80, 88, 90, 91, 100, 104, 105, 108, 110, 112, 117, 120, 126, 128]
theorem o130 : good 3113510400 130 p130 = true := by decide +kernel
def p131 : List ℕ := [1, 3, 5, 11, 14, 21, 26, 27, 32, 35, 40, 50, 54, 56, 65, 66, 75, 77, 81, 91, 96, 99, 104, 105, 110, 117, 120, 126, 128, 130]
theorem o131 : good 3113510400 131 p131 = true := by decide +kernel
def p132 : List ℕ := [2, 4, 6, 12, 15, 20, 22, 24, 27, 28, 32, 33, 36, 42, 44, 48, 52, 54, 55, 60, 66, 72, 77, 78, 80, 84, 88, 90, 96, 99, 100, 104, 105, 108, 110, 112, 117, 120, 126, 128, 130]
theorem o132 : good 3113510400 132 p132 = true := by decide +kernel
def p133 : List ℕ := [1, 3, 5, 7, 13, 16, 21, 25, 28, 33, 42, 45, 52, 55, 56, 63, 70, 77, 78, 81, 88, 91, 100, 105, 108, 112, 117, 120, 126, 128, 130, 132]
theorem o133 : good 3113510400 133 p133 = true := by decide +kernel
def p134 : List ℕ := [2, 4, 6, 8, 14, 22, 24, 26, 30, 35, 44, 50, 54, 56, 64, 70, 78, 80, 84, 90, 99, 104, 108, 110, 112, 120, 126, 128, 130, 132]
theorem o134 : good 3113510400 134 p134 = true := by decide +kernel
def p135 : List ℕ := [3, 5, 7, 9, 15, 18, 25, 27, 30, 35, 36, 39, 44, 45, 54, 55, 60, 63, 65, 70, 72, 75, 80, 81, 90, 91, 96, 99, 100, 105, 108, 110, 117, 120, 126, 128, 130, 132]
theorem o135 : good 3113510400 135 p135 = true := by decide +kernel
def p136 : List ℕ := [1, 4, 6, 8, 10, 16, 24, 26, 28, 32, 36, 40, 45, 48, 52, 55, 56, 64, 66, 70, 72, 80, 81, 84, 88, 91, 96, 100, 104, 108, 110, 112, 120, 126, 128, 130, 132, 135]
theorem o136 : good 3113510400 136 p136 = true := by decide +kernel
def p137 : List ℕ := [2, 5, 7, 9, 11, 20, 25, 27, 32, 33, 56, 60, 65, 72, 77, 81, 104, 105, 110, 112, 117, 126, 128, 130, 132, 135]
theorem o137 : good 3113510400 137 p137 = true := by decide +kernel
def p138 : List ℕ := [3, 6, 8, 10, 12, 18, 21, 26, 28, 30, 33, 39, 42, 48, 50, 54, 60, 63, 66, 72, 75, 78, 84, 88, 90, 96, 99, 105, 108, 110, 112, 117, 120, 126, 128, 130, 132, 135]
theorem o138 : good 3113510400 138 p138 = true := by decide +kernel
def p139 : List ℕ := [4, 7, 9, 11, 13, 22, 27, 35, 39, 40, 48, 55, 64, 75, 84, 91, 99, 100, 104, 112, 117, 126, 128, 130, 132, 135]
theorem o139 : good 3113510400 139 p139 = true := by decide +kernel
def p140 : List ℕ := [5, 8, 10, 12, 14, 20, 28, 30, 32, 35, 36, 40, 44, 50, 52, 56, 60, 63, 65, 70, 75, 77, 80, 84, 88, 90, 96, 100, 104, 105, 108, 110, 112, 120, 126, 128, 130, 132, 135]
theorem o140 : good 3113510400 140 p140 = true := by decide +kernel
def p141 : List ℕ := [1, 6, 9, 11, 13, 15, 21, 24, 33, 36, 42, 45, 50, 60, 63, 64, 66, 75, 77, 78, 81, 91, 96, 99, 105, 108, 117, 120, 126, 128, 130, 132, 135, 140]
theorem o141 : good 3113510400 141 p141 = true := by decide +kernel
def p142 : List ℕ := [2, 7, 10, 12, 14, 16, 22, 25, 30, 32, 42, 52, 54, 64, 65, 70, 72, 77, 78, 88, 90, 100, 110, 112, 117, 120, 126, 128, 130, 132, 135, 140]
theorem o142 : good 3113510400 142 p142 = true := by decide +kernel
def p143 : List ℕ := [3, 8, 11, 13, 15, 26, 33, 35, 39, 44, 52, 55, 63, 65, 66, 77, 78, 80, 88, 91, 99, 104, 108, 110, 117, 128, 130, 132, 135, 140]
theorem o143 : good 3113510400 143 p143 = true := by decide +kernel
def p144 : List ℕ := [1, 4, 9, 12, 14, 16, 18, 24, 27, 32, 36, 39, 40, 44, 45, 48, 54, 56, 60, 63, 64, 66, 72, 78, 80, 81, 84, 88, 90, 96, 99, 100, 104, 105, 108, 112, 117, 120, 126, 128, 130, 132, 135, 140, 143]
theorem o144 : good 3113510400 144 p144 = true := by decide +kernel
def p145 : List ℕ := [1, 2, 5, 10, 13, 15, 25, 28, 33, 35, 40, 45, 54, 55, 64, 65, 70, 75, 80, 81, 90, 91, 100, 105, 110, 112, 117, 120, 130, 132, 135, 140, 143, 144]
theorem o145 : good 3113510400 145 p145 = true := by decide +kernel
def p146 : List ℕ := [2, 3, 6, 11, 14, 16, 18, 20, 26, 36, 42, 50, 55, 56, 65, 66, 80, 81, 90, 91, 96, 104, 110, 120, 126, 128, 130, 132, 135, 140, 143, 144]
theorem o146 : good 3113510400 146 p146 = true := by decide +kernel
def p147 : List ℕ := [3, 4, 7, 12, 15, 21, 27, 30, 35, 39, 42, 48, 56, 63, 66, 70, 72, 75, 77, 81, 84, 91, 99, 105, 108, 112, 117, 120, 126, 132, 135, 140, 143, 144]
theorem o147 : good 3113510400 147 p147 = true := by decide +kernel
def p148 : List ℕ := [4, 5, 8, 13, 16, 18, 20, 22, 28, 36, 40, 44, 48, 52, 60, 64, 70, 78, 84, 88, 96, 100, 104, 108, 112, 120, 126, 128, 130, 132, 135, 140, 143, 144]
theorem o148 : good 3113510400 148 p148 = true := by decide +kernel
def p149 : List ℕ := [5, 6, 9, 14, 21, 32, 39, 44, 45, 50, 65, 72, 77, 84, 99, 104, 105, 110, 117, 128, 135, 140, 143, 144]
theorem o149 : good 3113510400 149 p149 = true := by decide +kernel
def p150 : List ℕ := [6, 7, 10, 15, 18, 20, 22, 24, 30, 33, 40, 42, 45, 50, 54, 60, 66, 70, 72, 75, 78, 80, 84, 90, 96, 100, 105, 108, 110, 117, 120, 126, 128, 130, 132, 135, 140, 143, 144]
theorem o150 : good 3113510400 150 p150 = true := by decide +kernel
def p151 : List ℕ := [1, 7, 8, 11, 16, 21, 25, 39, 52, 55, 60, 63, 70, 81, 88, 91, 96, 99, 112, 126, 130, 135, 140, 143, 144, 150]
theorem o151 : good 3113510400 151 p151 = true := by decide +kernel
def p152 : List ℕ := [2, 8, 9, 12, 20, 22, 24, 26, 32, 35, 40, 42, 44, 48, 52, 56, 64, 72, 75, 77, 80, 88, 96, 100, 104, 108, 110, 112, 117, 120, 126, 128, 130, 132, 140, 143, 144, 150]
theorem o152 : good 3113510400 152 p152 = true := by decide +kernel
def p153 : List ℕ := [3, 9, 10, 13, 18, 21, 25, 27, 33, 36, 45, 48, 54, 63, 65, 72, 75, 78, 81, 88, 90, 99, 105, 108, 117, 120, 126, 128, 132, 135, 140, 143, 144, 150]
theorem o153 : good 3113510400 153 p153 = true := by decide +kernel
def p154 : List ℕ := [4, 10, 11, 14, 22, 24, 26, 28, 42, 44, 50, 54, 55, 63, 64, 66, 70, 77, 84, 88, 90, 91, 99, 100, 104, 110, 112, 126, 128, 130, 132, 140, 143, 144, 150]
theorem o154 : good 3113510400 154 p154 = true := by decide +kernel
def p155 : List ℕ := [1, 5, 11, 12, 15, 20, 25, 27, 35, 45, 50, 55, 56, 64, 65, 75, 77, 78, 80, 90, 91, 99, 100, 105, 110, 120, 128, 130, 135, 140, 143, 144, 150, 154]
theorem o155 : good 3113510400 155 p155 = true := by decide +kernel
def p156 : List ℕ := [2, 6, 12, 13, 16, 21, 24, 26, 28, 30, 36, 39, 44, 48, 52, 56, 60, 65, 66, 72, 75, 78, 81, 84, 90, 91, 96, 100, 104, 108, 112, 117, 120, 126, 128, 130, 132, 135, 140, 143, 144, 150, 154]
theorem o156 : good 3113510400 156 p156 = true := by decide +kernel
def p157 : List ℕ := [1, 3, 7, 13, 14, 22, 25, 27, 40, 45, 52, 66, 77, 80, 91, 105, 112, 117, 130, 132, 135, 143, 144, 150, 154, 156]
theorem o157 : good 3113510400 157 p157 = true := by decide +kernel
def p158 : List ℕ := [2, 4, 8, 14, 15, 18, 26, 28, 30, 32, 48, 50, 54, 70, 77, 78, 80, 81, 88, 104, 108, 110, 126, 128, 130, 132, 140, 143, 144, 150, 154, 156]
theorem o158 : good 3113510400 158 p158 = true := by decide +kernel
def p159 : List ℕ := [3, 5, 9, 15, 16, 24, 27, 33, 39, 42, 54, 55, 60, 63, 75, 78, 81, 84, 96, 99, 104, 105, 117, 120, 126, 132, 135, 143, 144, 150, 154, 156]
theorem o159 : good 3113510400 159 p159 = true := by decide +kernel
def p160 : List ℕ := [4, 6, 10, 16, 20, 25, 28, 30, 32, 40, 48, 50, 52, 55, 56, 60, 64, 70, 72, 80, 88, 90, 96, 100, 104, 105, 108, 110, 112, 120, 128, 130, 132, 135, 140, 144, 150, 154, 156]
theorem o160 : good 3113510400 160 p160 = true := by decide +kernel
def p161 : List ℕ := [1, 5, 7, 11, 18, 21, 26, 33, 35, 44, 56, 65, 70, 77, 80, 81, 84, 91, 96, 105, 117, 126, 128, 135, 140, 143, 150, 154, 156, 160]
theorem o161 : good 3113510400 161 p161 = true := by decide +kernel
def p162 : List ℕ := [2, 6, 8, 12, 18, 22, 27, 30, 32, 36, 42, 45, 50, 52, 54, 63, 66, 72, 78, 81, 84, 90, 96, 99, 108, 110, 112, 117, 120, 126, 130, 132, 135, 140, 144, 150, 154, 156, 160]
theorem o162 : good 3113510400 162 p162 = true := by decide +kernel
def p163 : List ℕ := [1, 3, 7, 9, 13, 20, 28, 33, 35, 55, 63, 64, 72, 75, 88, 91, 99, 100, 108, 128, 130, 135, 143, 150, 154, 156, 160, 162]
theorem o163 : good 3113510400 163 p163 = true := by decide +kernel
def p164 : List ℕ := [2, 4, 8, 10, 14, 20, 21, 24, 32, 36, 44, 52, 54, 56, 60, 64, 65, 80, 84, 99, 100, 104, 108, 110, 112, 120, 128, 132, 140, 143, 144, 150, 154, 156, 160, 162]
theorem o164 : good 3113510400 164 p164 = true := by decide +kernel
def p165 : List ℕ := [3, 5, 9, 11, 15, 21, 22, 25, 30, 33, 35, 39, 45, 48, 55, 60, 65, 66, 75, 77, 81, 84, 88, 90, 99, 100, 105, 110, 117, 120, 126, 130, 132, 135, 140, 143, 144, 150, 154, 156, 160, 162]
theorem o165 : good 3113510400 165 p165 = true := by decide +kernel
def p166 : List ℕ := [1, 4, 6, 10, 12, 16, 22, 26, 36, 40, 54, 56, 66, 70, 75, 78, 88, 91, 96, 100, 110, 112, 126, 130, 140, 144, 150, 154, 156, 160, 162, 165]
theorem o166 : good 3113510400 166 p166 = true := by decide +kernel
def p167 : List ℕ := [2, 5, 7, 11, 13, 24, 27, 32, 35, 39, 50, 55, 63, 77, 90, 104, 112, 117, 128, 132, 135, 140, 143, 154, 156, 160, 162, 165]
theorem o167 : good 3113510400 167 p167 = true := by decide +kernel
def p168 : List ℕ := [3, 6, 8, 12, 14, 18, 24, 25, 28, 33, 36, 40, 42, 48, 56, 60, 63, 64, 72, 77, 78, 80, 84, 88, 90, 91, 96, 104, 105, 108, 112, 120, 126, 128, 132, 135, 140, 143, 144, 150, 154, 156, 160, 162, 165]
theorem o168 : good 3113510400 168 p168 = true := by decide +kernel
def p169 : List ℕ := [1, 4, 7, 9, 13, 15, 25, 26, 39, 52, 64, 65, 70, 78, 81, 88, 91, 99, 104, 105, 117, 130, 143, 144, 154, 156, 160, 162, 165, 168]
theorem o169 : good 3113510400 169 p169 = true := by decide +kernel
def p170 : List ℕ := [2, 5, 8, 10, 14, 16, 20, 26, 27, 30, 35, 40, 42, 44, 50, 60, 65, 66, 70, 80, 90, 100, 104, 105, 110, 120, 126, 128, 130, 135, 140, 143, 144, 150, 154, 156, 160, 162, 165, 168]
theorem o170 : good 3113510400 170 p170 = true := by decide +kernel
def p171 : List ℕ := [3, 6, 9, 11, 15, 21, 27, 28, 36, 39, 45, 54, 63, 66, 72, 75, 80, 81, 90, 91, 96, 99, 105, 108, 117, 126, 132, 135, 143, 144, 150, 156, 160, 162, 165, 168]
theorem o171 : good 3113510400 171 p171 = true := by decide +kernel
def p172 : List ℕ := [4, 7, 10, 12, 16, 18, 22, 28, 32, 40, 42, 44, 52, 55, 60, 64, 72, 81, 84, 88, 91, 100, 108, 112, 117, 120, 128, 130, 132, 140, 144, 150, 154, 156, 160, 162, 165, 168]
theorem o172 : good 3113510400 172 p172 = true := by decide +kernel
def p173 : List ℕ := [5, 8, 11, 13, 30, 33, 45, 56, 63, 65, 77, 96, 108, 110, 117, 128, 140, 143, 160, 162, 165, 168]
theorem o173 : good 3113510400 173 p173 = true := by decide +kernel
def p174 : List ℕ := [6, 9, 12, 14, 18, 20, 24, 30, 39, 42, 44, 48, 54, 64, 66, 70, 75, 78, 84, 90, 96, 99, 104, 108, 110, 120, 126, 130, 132, 135, 144, 150, 154, 156, 160, 162, 165, 168]
theorem o174 : good 3113510400 174 p174 = true := by decide +kernel
def p175 : List ℕ := [7, 10, 13, 15, 21, 25, 32, 35, 40, 45, 55, 63, 65, 70, 75, 84, 91, 100, 105, 110, 112, 120, 130, 135, 140, 143, 150, 154, 160, 162, 165, 168]
theorem o175 : good 3113510400 175 p175 = true := by decide +kernel
def p176 : List ℕ := [1, 8, 11, 14, 16, 20, 22, 26, 32, 33, 36, 44, 48, 50, 56, 64, 66, 72, 77, 80, 88, 96, 99, 104, 110, 112, 120, 126, 128, 132, 140, 143, 144, 150, 154, 156, 160, 162, 165, 168, 175]
theorem o176 : good 3113510400 176 p176 = true := by decide +kernel
def p177 : List ℕ := [1, 2, 9, 12, 15, 21, 27, 33, 42, 45, 60, 65, 72, 77, 78, 81, 96, 99, 100, 105, 112, 117, 132, 135, 144, 150, 156, 162, 165, 168, 175, 176]
theorem o177 : good 3113510400 177 p177 = true := by decide +kernel
def p178 : List ℕ := [2, 3, 10, 13, 16, 18, 22, 24, 28, 35, 48, 50, 52, 66, 70, 78, 88, 90, 100, 108, 112, 126, 128, 130, 143, 150, 154, 156, 160, 162, 165, 168, 175, 176]
theorem o178 : good 3113510400 178 p178 = true := by decide +kernel
def p179 : List ℕ := [3, 4, 11, 14, 25, 35, 36, 39, 44, 75, 80, 88, 91, 99, 104, 135, 140, 143, 144, 154, 165, 168, 175, 176]
theorem o179 : good 3113510400 179 p179 = true := by decide +kernel
def p180 : List ℕ := [4, 5, 12, 15, 18, 20, 24, 26, 30, 36, 40, 45, 48, 50, 52, 54, 60, 63, 70, 72, 75, 80, 81, 84, 90, 96, 99, 100, 105, 108, 110, 117, 120, 126, 128, 130, 132, 135, 140, 144, 150, 154, 156, 160, 162, 165, 168, 175, 176]
theorem o180 : good 3113510400 180 p180 = true := by decide +kernel
def p181 : List ℕ := [1, 5, 6, 13, 16, 21, 25, 27, 55, 64, 77, 81, 90, 91, 100, 104, 117, 126, 154, 156, 160, 165, 168, 175, 176, 180]
theorem o181 : good 3113510400 181 p181 = true := by decide +kernel
def p182 : List ℕ := [2, 6, 7, 14, 20, 22, 26, 28, 32, 39, 42, 50, 52, 54, 56, 65, 70, 72, 77, 78, 91, 104, 105, 110, 112, 117, 126, 128, 130, 132, 140, 143, 150, 154, 156, 160, 162, 168, 175, 176, 180]
theorem o182 : good 3113510400 182 p182 = true := by decide +kernel
def p183 : List ℕ := [1, 3, 7, 8, 15, 18, 21, 27, 33, 39, 40, 48, 55, 63, 66, 75, 78, 84, 99, 105, 108, 117, 120, 128, 135, 143, 144, 150, 156, 162, 165, 168, 175, 176, 180, 182]
theorem o183 : good 3113510400 183 p183 = true := by decide +kernel
def p184 : List ℕ := [2, 4, 8, 9, 16, 22, 24, 28, 30, 40, 44, 52, 54, 56, 64, 72, 80, 84, 88, 96, 100, 104, 112, 120, 128, 130, 132, 140, 144, 154, 156, 160, 162, 168, 175, 176, 180, 182]
theorem o184 : good 3113510400 184 p184 = true := by decide +kernel
def p185 : List ℕ := [3, 5, 9, 10, 20, 25, 35, 42, 45, 50, 55, 65, 75, 77, 80, 81, 104, 105, 108, 110, 120, 130, 135, 140, 143, 150, 160, 165, 175, 176, 180, 182]
theorem o185 : good 3113510400 185 p185 = true := by decide +kernel
def p186 : List ℕ := [4, 6, 10, 11, 18, 21, 24, 26, 30, 32, 36, 42, 54, 56, 60, 66, 78, 81, 90, 96, 105, 108, 120, 126, 130, 132, 144, 150, 154, 156, 160, 162, 165, 168, 175, 176, 180, 182]
theorem o186 : good 3113510400 186 p186 = true := by decide +kernel
def p187 : List ℕ := [5, 7, 11, 12, 22, 25, 27, 33, 44, 52, 55, 70, 75, 77, 88, 91, 96, 99, 110, 112, 117, 132, 135, 143, 154, 160, 162, 165, 175, 176, 180, 182]
theorem o187 : good 3113510400 187 p187 = true := by decide +kernel
def p188 : List ℕ := [6, 8, 12, 13, 20, 26, 28, 32, 44, 45, 48, 56, 60, 78, 80, 84, 88, 100, 104, 108, 110, 128, 132, 140, 143, 144, 156, 160, 162, 168, 175, 176, 180, 182]
theorem o188 : good 3113510400 188 p188 = true := by decide +kernel
def p189 : List ℕ := [7, 9, 13, 14, 21, 24, 27, 33, 35, 39, 45, 54, 63, 72, 77, 81, 84, 90, 99, 105, 108, 112, 117, 126, 135, 144, 150, 154, 156, 162, 165, 168, 175, 176, 180, 182]
theorem o189 : good 3113510400 189 p189 = true := by decide +kernel
def p190 : List ℕ := [1, 8, 10, 14, 15, 22, 25, 28, 30, 36, 40, 50, 55, 60, 64, 70, 78, 80, 90, 91, 99, 100, 110, 112, 120, 126, 130, 135, 140, 150, 154, 160, 162, 165, 168, 175, 176, 180, 182, 189]
theorem o190 : good 3113510400 190 p190 = true := by decide +kernel
def p191 : List ℕ := [2, 9, 11, 15, 16, 26, 35, 48, 56, 63, 65, 81, 91, 100, 110, 126, 128, 135, 143, 156, 165, 175, 176, 180, 182, 189]
theorem o191 : good 3113510400 191 p191 = true := by decide +kernel
def p192 : List ℕ := [3, 10, 12, 16, 24, 27, 30, 32, 36, 42, 48, 52, 60, 64, 66, 72, 75, 80, 84, 88, 96, 104, 108, 112, 117, 120, 126, 128, 132, 140, 144, 150, 156, 160, 162, 165, 168, 176, 180, 182, 189]
theorem o192 : good 3113510400 192 p192 = true := by decide +kernel
def p193 : List ℕ := [1, 4, 11, 13, 18, 25, 28, 33, 39, 50, 63, 65, 81, 88, 105, 112, 128, 130, 143, 154, 160, 165, 168, 175, 180, 182, 189, 192]
theorem o193 : good 3113510400 193 p193 = true := by decide +kernel
def p194 : List ℕ := [2, 5, 12, 14, 18, 26, 32, 40, 44, 50, 54, 64, 66, 77, 84, 90, 104, 110, 117, 128, 130, 140, 144, 150, 154, 162, 168, 176, 180, 182, 189, 192]
theorem o194 : good 3113510400 194 p194 = true := by decide +kernel
def p195 : List ℕ := [3, 6, 13, 15, 20, 27, 30, 33, 35, 39, 45, 52, 55, 60, 63, 65, 75, 78, 90, 91, 96, 99, 104, 105, 117, 120, 130, 132, 135, 140, 143, 150, 156, 160, 162, 165, 168, 175, 180, 182, 189, 192]
theorem o195 : good 3113510400 195 p195 = true := by decide +kernel
def p196 : List ℕ := [1, 4, 7, 14, 16, 20, 21, 28, 36, 40, 42, 52, 56, 64, 66, 70, 84, 88, 91, 96, 100, 105, 108, 112, 126, 130, 132, 140, 144, 154, 156, 160, 168, 175, 176, 180, 182, 189, 192, 195]
theorem o196 : good 3113510400 196 p196 = true := by decide +kernel
def p197 : List ℕ := [2, 5, 8, 15, 21, 22, 32, 35, 54, 65, 77, 80, 117, 120, 132, 143, 162, 165, 175, 176, 182, 189, 192, 195]
theorem o197 : good 3113510400 197 p197 = true := by decide +kernel
def p198 : List ℕ := [3, 6, 9, 16, 18, 22, 30, 33, 36, 42, 44, 48, 54, 55, 63, 66, 70, 72, 78, 81, 88, 90, 99, 108, 110, 117, 120, 126, 128, 132, 135, 143, 144, 150, 154, 156, 162, 165, 168, 176, 180, 182, 189, 192, 195]
theorem o198 : good 3113510400 198 p198 = true := by decide +kernel
def p199 : List ℕ := [1, 4, 7, 10, 24, 39, 45, 55, 56, 64, 91, 99, 100, 108, 135, 143, 144, 154, 160, 175, 189, 192, 195, 198]
theorem o199 : good 3113510400 199 p199 = true := by decide +kernel
def p200 : List ℕ := [2, 5, 8, 11, 18, 20, 24, 25, 32, 35, 40, 44, 50, 56, 60, 65, 70, 72, 80, 88, 90, 96, 100, 104, 110, 112, 120, 128, 130, 135, 140, 144, 150, 156, 160, 165, 168, 175, 176, 180, 182, 189, 192, 195, 198]
theorem o200 : good 3113510400 200 p200 = true := by decide +kernel
def p201 : List ℕ := [1, 3, 6, 9, 12, 21, 25, 26, 33, 36, 39, 45, 66, 75, 81, 84, 91, 96, 105, 110, 117, 120, 126, 135, 156, 162, 165, 168, 175, 176, 180, 189, 192, 195, 198, 200]
theorem o201 : good 3113510400 201 p201 = true := by decide +kernel
def p202 : List ℕ := [2, 4, 7, 10, 13, 20, 22, 26, 27, 40, 42, 48, 52, 70, 72, 90, 112, 130, 132, 150, 154, 160, 162, 175, 176, 180, 182, 189, 192, 195, 198, 200]
theorem o202 : good 3113510400 202 p202 = true := by decide +kernel
def p203 : List ℕ := [3, 5, 8, 11, 14, 21, 27, 28, 35, 60, 63, 75, 77, 91, 99, 104, 112, 126, 128, 140, 143, 168, 175, 176, 182, 189, 192, 195, 198, 200]
theorem o203 : good 3113510400 203 p203 = true := by decide +kernel
def p204 : List ℕ := [4, 6, 9, 12, 15, 22, 24, 28, 36, 39, 42, 44, 48, 50, 54, 60, 64, 72, 78, 84, 96, 99, 100, 104, 105, 108, 120, 126, 132, 140, 144, 150, 154, 156, 160, 162, 165, 168, 176, 180, 182, 189, 192, 195, 198, 200]
theorem o204 : good 3113510400 204 p204 = true := by decide +kernel
def p205 : List ℕ := [5, 7, 10, 13, 16, 25, 30, 40, 45, 55, 65, 70, 75, 77, 88, 100, 105, 117, 128, 130, 135, 140, 150, 160, 165, 175, 180, 189, 192, 195, 198, 200]
theorem o205 : good 3113510400 205 p205 = true := by decide +kernel
def p206 : List ℕ := [6, 8, 11, 14, 24, 26, 30, 44, 50, 52, 56, 63, 66, 78, 80, 96, 110, 126, 128, 140, 143, 150, 154, 156, 162, 176, 180, 182, 192, 195, 198, 200]
theorem o206 : good 3113510400 206 p206 = true := by decide +kernel
def p207 : List ℕ := [7, 9, 12, 15, 18, 25, 27, 32, 39, 42, 45, 63, 64, 72, 75, 77, 81, 90, 99, 108, 117, 126, 130, 132, 135, 143, 144, 162, 165, 168, 175, 180, 182, 189, 192, 195, 198, 200]
theorem o207 : good 3113510400 207 p207 = true := by decide +kernel
def p208 : List ℕ := [8, 10, 13, 16, 26, 28, 32, 33, 40, 48, 52, 54, 64, 65, 78, 80, 88, 91, 96, 100, 104, 108, 112, 117, 120, 128, 130, 143, 144, 154, 156, 160, 168, 175, 176, 180, 182, 192, 195, 198, 200]
theorem o208 : good 3113510400 208 p208 = true := by decide +kernel
def p209 : List ℕ := [1, 9, 11, 14, 20, 27, 33, 44, 55, 65, 66, 77, 81, 99, 104, 105, 110, 128, 132, 143, 144, 154, 165, 176, 182, 189, 195, 198, 200, 208]
theorem o209 : good 3113510400 209 p209 = true := by decide +kernel
def p210 : List ℕ := [2, 10, 12, 15, 18, 21, 28, 30, 35, 42, 45, 48, 50, 54, 56, 60, 66, 70, 75, 78, 80, 84, 90, 100, 105, 110, 120, 126, 130, 132, 135, 140, 144, 150, 154, 156, 160, 162, 165, 168, 175, 180, 182, 189, 192, 195, 198, 200, 208]
theorem o210 : good 3113510400 210 p210 = true := by decide +kernel
def p211 : List ℕ := [1, 3, 11, 13, 16, 22, 35, 36, 55, 81, 91, 99, 112, 120, 130, 156, 175, 176, 189, 195, 198, 200, 208, 210]
theorem o211 : good 3113510400 211 p211 = true := by decide +kernel
def p212 : List ℕ := [2, 4, 12, 14, 20, 30, 32, 36, 44, 50, 52, 56, 72, 77, 80, 84, 100, 104, 108, 112, 128, 132, 135, 140, 156, 160, 162, 168, 176, 180, 182, 192, 198, 200, 208, 210]
theorem o212 : good 3113510400 212 p212 = true := by decide +kernel
def p213 : List ℕ := [3, 5, 13, 15, 18, 21, 24, 33, 45, 48, 63, 70, 78, 81, 96, 105, 108, 117, 132, 135, 143, 150, 165, 168, 180, 189, 192, 195, 198, 200, 208, 210]
theorem o213 : good 3113510400 213 p213 = true := by decide +kernel
def p214 : List ℕ := [4, 6, 14, 16, 22, 25, 32, 39, 52, 54, 60, 64, 70, 84, 88, 104, 110, 126, 130, 144, 150, 154, 160, 162, 175, 182, 189, 192, 198, 200, 208, 210]
theorem o214 : good 3113510400 214 p214 = true := by decide +kernel
def p215 : List ℕ := [5, 7, 15, 20, 26, 33, 35, 39, 40, 50, 55, 65, 72, 75, 80, 105, 110, 135, 140, 143, 150, 160, 165, 175, 176, 180, 182, 189, 195, 200, 208, 210]
theorem o215 : good 3113510400 215 p215 = true := by decide +kernel
def p216 : List ℕ := [6, 8, 16, 18, 21, 24, 27, 36, 40, 48, 54, 56, 60, 66, 72, 81, 84, 88, 90, 96, 99, 104, 108, 112, 117, 120, 126, 128, 132, 135, 144, 150, 156, 160, 162, 168, 176, 180, 189, 192, 195, 198, 200, 208, 210]
theorem o216 : good 3113510400 216 p216 = true := by decide +kernel
def p217 : List ℕ := [1, 7, 9, 22, 25, 28, 35, 42, 52, 55, 63, 77, 91, 100, 105, 112, 117, 126, 140, 154, 162, 165, 175, 182, 189, 192, 195, 208, 210, 216]
theorem o217 : good 3113510400 217 p217 = true := by decide +kernel
def p218 : List ℕ := [2, 8, 10, 18, 20, 26, 36, 42, 50, 56, 64, 75, 78, 88, 90, 108, 110, 128, 130, 140, 143, 154, 162, 168, 176, 182, 192, 198, 200, 208, 210, 216]
theorem o218 : good 3113510400 218 p218 = true := by decide +kernel
def p219 : List ℕ := [3, 9, 11, 21, 24, 27, 30, 39, 44, 54, 63, 65, 75, 84, 91, 99, 120, 128, 135, 144, 154, 156, 165, 175, 180, 189, 192, 195, 198, 208, 210, 216]
theorem o219 : good 3113510400 219 p219 = true := by decide +kernel
def p220 : List ℕ := [4, 10, 12, 20, 22, 25, 28, 40, 44, 45, 52, 55, 60, 64, 66, 70, 77, 80, 88, 90, 100, 108, 110, 112, 120, 130, 132, 140, 143, 150, 154, 156, 160, 165, 168, 175, 176, 180, 192, 195, 198, 200, 208, 210, 216]
theorem o220 : good 3113510400 220 p220 = true := by decide +kernel
def p221 : List ℕ := [1, 5, 11, 13, 21, 26, 32, 39, 45, 56, 65, 77, 78, 81, 91, 104, 117, 130, 140, 143, 144, 156, 165, 176, 182, 189, 195, 200, 208, 210, 216, 220]
theorem o221 : good 3113510400 221 p221 = true := by decide +kernel
def p222 : List ℕ := [2, 6, 12, 14, 22, 24, 27, 30, 33, 40, 42, 54, 60, 66, 72, 78, 90, 96, 105, 110, 112, 117, 126, 132, 144, 150, 156, 162, 168, 180, 182, 189, 192, 195, 198, 200, 208, 210, 216, 220]
theorem o222 : good 3113510400 222 p222 = true := by decide +kernel
def p223 : List ℕ := [3, 7, 13, 15, 25, 28, 48, 55, 63, 80, 88, 91, 132, 135, 143, 160, 168, 175, 195, 198, 208, 210, 216, 220]
theorem o223 : good 3113510400 223 p223 = true := by decide +kernel
def p224 : List ℕ := [4, 8, 14, 16, 24, 26, 32, 35, 42, 44, 48, 56, 64, 70, 80, 81, 84, 96, 104, 112, 120, 128, 140, 143, 144, 154, 160, 168, 176, 180, 182, 189, 192, 198, 200, 208, 210, 216, 220]
theorem o224 : good 3113510400 224 p224 = true := by decide +kernel
def p225 : List ℕ := [1, 5, 9, 15, 25, 27, 30, 33, 36, 45, 50, 60, 63, 65, 75, 81, 90, 99, 105, 108, 117, 120, 126, 135, 144, 150, 160, 162, 165, 175, 180, 189, 192, 195, 198, 200, 210, 216, 220, 224]
theorem o225 : good 3113510400 225 p225 = true := by decide +kernel
def p226 : List ℕ := [1, 2, 6, 10, 16, 18, 26, 28, 44, 50, 64, 66, 70, 72, 91, 96, 100, 126, 130, 135, 154, 156, 160, 162, 176, 182, 198, 200, 208, 210, 216, 220, 224, 225]
theorem o226 : good 3113510400 226 p226 = true := by decide +kernel
def p227 : List ℕ := [2, 3, 7, 11, 27, 32, 35, 45, 52, 65, 77, 84, 99, 110, 117, 128, 143, 150, 162, 175, 182, 192, 195, 200, 216, 220, 224, 225]
theorem o227 : good 3113510400 227 p227 = true := by decide +kernel
def p228 : List ℕ := [3, 4, 8, 12, 18, 20, 28, 30, 33, 36, 39, 48, 52, 60, 63, 66, 72, 78, 84, 88, 96, 100, 108, 120, 128, 132, 140, 144, 150, 156, 162, 165, 168, 176, 180, 189, 192, 195, 198, 200, 208, 210, 216, 220, 224, 225]
theorem o228 : good 3113510400 228 p228 = true := by decide +kernel
def p229 : List ℕ := [4, 5, 9, 13, 21, 40, 54, 64, 75, 99, 112, 117, 130, 154, 165, 175, 189, 208, 216, 220, 224, 225]
theorem o229 : good 3113510400 229 p229 = true := by decide +kernel
def p230 : List ℕ := [5, 6, 10, 14, 20, 22, 30, 32, 35, 48, 50, 54, 55, 65, 70, 80, 90, 100, 104, 110, 120, 126, 130, 140, 150, 160, 165, 175, 176, 180, 182, 195, 198, 200, 208, 210, 216, 220, 224, 225]
theorem o230 : good 3113510400 230 p230 = true := by decide +kernel
def p231 : List ℕ := [6, 7, 11, 15, 21, 33, 36, 39, 42, 55, 56, 63, 66, 75, 77, 81, 88, 91, 96, 99, 105, 126, 132, 135, 140, 143, 150, 154, 156, 165, 168, 175, 176, 189, 192, 195, 198, 210, 216, 220, 224, 225]
theorem o231 : good 3113510400 231 p231 = true := by decide +kernel
def p232 : List ℕ := [1, 7, 8, 12, 16, 22, 24, 32, 40, 50, 52, 56, 64, 70, 72, 78, 88, 100, 104, 112, 120, 128, 132, 144, 154, 160, 162, 168, 176, 180, 182, 192, 200, 208, 210, 216, 220, 224, 225, 231]
theorem o232 : good 3113510400 232 p232 = true := by decide +kernel
def p233 : List ℕ := [2, 8, 9, 13, 25, 33, 35, 44, 65, 77, 90, 105, 128, 143, 156, 168, 189, 198, 200, 208, 220, 224, 225, 231]
theorem o233 : good 3113510400 233 p233 = true := by decide +kernel
def p234 : List ℕ := [3, 9, 10, 14, 18, 24, 26, 36, 39, 42, 45, 52, 54, 66, 72, 78, 80, 84, 90, 91, 99, 104, 108, 117, 126, 130, 135, 143, 144, 150, 154, 156, 162, 168, 180, 182, 189, 192, 195, 198, 208, 210, 216, 220, 224, 225, 231]
theorem o234 : good 3113510400 234 p234 = true := by decide +kernel
def p235 : List ℕ := [1, 4, 10, 11, 15, 25, 27, 35, 40, 55, 60, 70, 75, 81, 91, 100, 105, 130, 135, 144, 154, 160, 165, 175, 180, 195, 200, 208, 210, 220, 224, 225, 231, 234]
theorem o235 : good 3113510400 235 p235 = true := by decide +kernel
def p236 : List ℕ := [2, 5, 11, 12, 16, 20, 26, 28, 36, 44, 54, 56, 60, 80, 96, 104, 108, 110, 126, 128, 132, 140, 156, 176, 180, 182, 192, 200, 208, 210, 216, 220, 224, 225, 231, 234]
theorem o236 : good 3113510400 236 p236 = true := by decide +kernel
def p237 : List ℕ := [3, 6, 12, 13, 21, 27, 39, 42, 45, 48, 55, 72, 75, 77, 81, 105, 117, 120, 132, 156, 160, 162, 165, 182, 189, 192, 195, 198, 210, 216, 224, 225, 231, 234]
theorem o237 : good 3113510400 237 p237 = true := by decide +kernel
def p238 : List ℕ := [4, 7, 13, 14, 18, 22, 28, 30, 40, 56, 63, 70, 78, 84, 88, 108, 110, 112, 126, 128, 130, 150, 154, 160, 168, 175, 182, 198, 208, 210, 216, 220, 224, 225, 231, 234]
theorem o238 : good 3113510400 238 p238 = true := by decide +kernel
def p239 : List ℕ := [5, 8, 14, 15, 39, 44, 50, 63, 64, 77, 96, 99, 104, 135, 140, 143, 162, 175, 176, 189, 195, 200, 224, 225, 231, 234]
theorem o239 : good 3113510400 239 p239 = true := by decide +kernel
def p240 : List ℕ := [6, 9, 15, 16, 20, 24, 30, 32, 40, 42, 45, 48, 60, 64, 65, 72, 75, 78, 80, 84, 90, 96, 100, 105, 108, 110, 112, 120, 128, 130, 132, 135, 140, 144, 150, 156, 160, 162, 165, 168, 175, 176, 180, 192, 195, 198, 200, 208, 210, 216, 220, 224, 225, 231, 234]
theorem o240 : good 3113510400 240 p240 = true := by decide +kernel
def p241 : List ℕ := [1, 7, 10, 16, 21, 25, 33, 52, 65, 66, 81, 91, 150, 160, 175, 176, 189, 208, 216, 220, 225, 231, 234, 240]
theorem o241 : good 3113510400 241 p241 = true := by decide +kernel
def p242 : List ℕ := [2, 8, 11, 18, 22, 26, 32, 42, 44, 50, 60, 66, 77, 80, 88, 99, 110, 112, 130, 132, 143, 154, 162, 165, 176, 182, 192, 198, 200, 210, 216, 220, 224, 231, 234, 240]
theorem o242 : good 3113510400 242 p242 = true := by decide +kernel
def p243 : List ℕ := [3, 9, 12, 18, 27, 33, 35, 45, 48, 54, 63, 75, 78, 81, 99, 100, 108, 117, 126, 135, 143, 144, 162, 165, 168, 180, 189, 195, 198, 208, 210, 216, 225, 231, 234, 240]
theorem o243 : good 3113510400 243 p243 = true := by decide +kernel
def p244 : List ℕ := [1, 4, 10, 13, 20, 24, 28, 36, 44, 52, 55, 64, 84, 88, 90, 100, 104, 112, 132, 140, 144, 154, 156, 160, 180, 189, 192, 200, 208, 216, 220, 224, 231, 234, 240, 243]
theorem o244 : good 3113510400 244 p244 = true := by decide +kernel
def p245 : List ℕ := [2, 5, 11, 14, 20, 21, 25, 35, 45, 50, 56, 63, 65, 70, 77, 80, 91, 105, 110, 117, 128, 135, 140, 154, 165, 168, 175, 180, 182, 189, 195, 200, 210, 220, 224, 225, 231, 234, 240, 243]
theorem o245 : good 3113510400 245 p245 = true := by decide +kernel
def p246 : List ℕ := [3, 6, 12, 15, 21, 22, 26, 30, 36, 48, 54, 64, 66, 70, 78, 81, 84, 90, 96, 120, 126, 150, 156, 162, 165, 168, 176, 180, 182, 192, 198, 210, 216, 220, 224, 225, 231, 234, 240, 243]
theorem o246 : good 3113510400 246 p246 = true := by decide +kernel
def p247 : List ℕ := [4, 7, 13, 16, 22, 27, 39, 52, 55, 65, 72, 91, 104, 112, 117, 130, 135, 143, 156, 175, 182, 192, 195, 208, 220, 225, 231, 234, 240, 243]
theorem o247 : good 3113510400 247 p247 = true := by decide +kernel
def p248 : List ℕ := [5, 8, 14, 24, 28, 32, 40, 48, 50, 56, 66, 72, 80, 88, 104, 105, 108, 120, 128, 140, 143, 144, 160, 168, 176, 182, 192, 198, 200, 208, 216, 220, 224, 234, 240, 243]
theorem o248 : good 3113510400 248 p248 = true := by decide +kernel
def p249 : List ℕ := [6, 9, 15, 18, 24, 25, 33, 39, 54, 60, 81, 84, 99, 105, 117, 132, 144, 150, 165, 168, 189, 195, 210, 216, 224, 225, 231, 234, 240, 243]
theorem o249 : good 3113510400 249 p249 = true := by decide +kernel
def p250 : List ℕ := [7, 10, 16, 25, 26, 30, 40, 42, 50, 52, 55, 70, 75, 88, 90, 96, 100, 110, 120, 130, 140, 150, 154, 160, 162, 175, 180, 195, 198, 200, 208, 210, 220, 224, 225, 234, 240, 243]
theorem o250 : good 3113510400 250 p250 = true := by decide +kernel
def p251 : List ℕ := [8, 11, 20, 26, 27, 35, 56, 75, 91, 108, 143, 160, 176, 195, 216, 224, 225, 231, 240, 243]
theorem o251 : good 3113510400 251 p251 = true := by decide +kernel
def p252 : List ℕ := [9, 12, 18, 21, 27, 28, 32, 36, 42, 44, 52, 54, 60, 63, 70, 72, 77, 84, 90, 96, 108, 112, 117, 120, 126, 132, 135, 140, 144, 156, 162, 168, 175, 180, 182, 189, 192, 198, 200, 208, 210, 216, 220, 224, 225, 231, 234, 240, 243]
theorem o252 : good 3113510400 252 p252 = true := by decide +kernel
def p253 : List ℕ := [1, 10, 13, 22, 28, 33, 45, 55, 64, 77, 78, 88, 91, 99, 110, 143, 154, 162, 165, 175, 176, 189, 198, 208, 220, 225, 231, 240, 243, 252]
theorem o253 : good 3113510400 253 p253 = true := by decide +kernel
def p254 : List ℕ := [2, 11, 14, 20, 30, 44, 54, 56, 65, 72, 78, 100, 104, 110, 126, 128, 144, 150, 154, 176, 182, 189, 198, 200, 210, 224, 234, 240, 243, 252]
theorem o254 : good 3113510400 254 p254 = true := by decide +kernel
def p255 : List ℕ := [3, 12, 15, 21, 24, 30, 35, 39, 45, 55, 60, 63, 66, 75, 80, 90, 99, 105, 112, 120, 135, 143, 150, 156, 165, 175, 180, 189, 192, 195, 200, 210, 216, 220, 225, 231, 234, 240, 243, 252]
theorem o255 : good 3113510400 255 p255 = true := by decide +kernel
def p256 : List ℕ := [4, 13, 16, 22, 25, 32, 36, 40, 48, 56, 64, 80, 81, 88, 91, 96, 100, 112, 126, 128, 130, 144, 156, 160, 165, 168, 175, 176, 192, 200, 208, 216, 220, 224, 231, 234, 240, 243, 252]
theorem o256 : good 3113510400 256 p256 = true := by decide +kernel
def p257 : List ℕ := [1, 5, 14, 26, 32, 33, 65, 75, 77, 81, 117, 140, 176, 180, 182, 192, 224, 225, 231, 243, 252, 256]
theorem o257 : good 3113510400 257 p257 = true := by decide +kernel
def p258 : List ℕ := [2, 6, 15, 18, 24, 27, 33, 42, 48, 50, 60, 63, 66, 78, 90, 96, 104, 108, 126, 128, 130, 132, 150, 154, 162, 168, 180, 192, 195, 198, 208, 210, 216, 225, 231, 234, 240, 243, 252, 256]
theorem o258 : good 3113510400 258 p258 = true := by decide +kernel
def p259 : List ℕ := [3, 7, 16, 25, 28, 35, 39, 64, 70, 77, 84, 91, 99, 105, 154, 160, 168, 175, 182, 189, 195, 220, 224, 231, 234, 243, 252, 256]
theorem o259 : good 3113510400 259 p259 = true := by decide +kernel
def p260 : List ℕ := [4, 8, 20, 26, 35, 36, 40, 44, 50, 52, 60, 65, 78, 80, 84, 100, 104, 110, 117, 120, 128, 130, 132, 140, 143, 150, 156, 160, 176, 180, 182, 195, 200, 208, 210, 216, 220, 224, 225, 234, 240, 252, 256]
theorem o260 : good 3113510400 260 p260 = true := by decide +kernel
def p261 : List ℕ := [1, 5, 9, 18, 21, 27, 30, 36, 45, 63, 66, 72, 81, 96, 99, 105, 117, 126, 135, 144, 156, 162, 165, 180, 189, 195, 198, 216, 225, 231, 234, 240, 243, 252, 256, 260]
theorem o261 : good 3113510400 261 p261 = true := by decide +kernel
def p262 : List ℕ := [2, 6, 10, 22, 28, 42, 52, 54, 64, 70, 80, 100, 108, 112, 130, 132, 150, 154, 162, 182, 192, 198, 208, 210, 220, 234, 240, 252, 256, 260]
theorem o262 : good 3113510400 262 p262 = true := by decide +kernel
def p263 : List ℕ := [3, 7, 11, 20, 32, 39, 55, 63, 65, 81, 88, 120, 128, 135, 143, 175, 182, 198, 200, 208, 224, 231, 243, 252, 256, 260]
theorem o263 : good 3113510400 263 p263 = true := by decide +kernel
def p264 : List ℕ := [4, 8, 12, 21, 24, 30, 33, 39, 40, 44, 48, 54, 56, 64, 66, 72, 75, 84, 88, 96, 99, 104, 108, 110, 120, 132, 144, 154, 156, 160, 165, 168, 176, 180, 189, 192, 198, 200, 208, 210, 216, 220, 224, 225, 231, 234, 240, 243, 252, 256, 260]
theorem o264 : good 3113510400 264 p264 = true := by decide +kernel
def p265 : List ℕ := [1, 5, 9, 13, 22, 25, 40, 45, 55, 65, 70, 90, 100, 105, 130, 135, 160, 165, 175, 195, 200, 210, 220, 225, 240, 243, 252, 256, 260, 264]
theorem o265 : good 3113510400 265 p265 = true := by decide +kernel
def p266 : List ℕ := [2, 6, 10, 14, 26, 32, 35, 42, 50, 56, 66, 77, 84, 90, 91, 104, 110, 112, 126, 140, 154, 156, 162, 175, 176, 182, 189, 200, 210, 216, 224, 231, 234, 240, 252, 256, 260, 264]
theorem o266 : good 3113510400 266 p266 = true := by decide +kernel
def p267 : List ℕ := [3, 7, 11, 15, 24, 27, 33, 36, 42, 72, 75, 78, 91, 99, 105, 117, 132, 135, 150, 162, 168, 176, 189, 192, 195, 225, 231, 234, 240, 243, 252, 256, 260, 264]
theorem o267 : good 3113510400 267 p267 = true := by decide +kernel
def p268 : List ℕ := [4, 8, 12, 16, 25, 28, 44, 48, 52, 60, 70, 88, 100, 108, 112, 128, 140, 156, 160, 168, 180, 198, 208, 216, 220, 224, 240, 243, 252, 256, 260, 264]
theorem o268 : good 3113510400 268 p268 = true := by decide +kernel
def p269 : List ℕ := [5, 9, 13, 26, 35, 44, 45, 77, 80, 104, 126, 143, 165, 189, 192, 224, 225, 234, 243, 256, 260, 264]
theorem o269 : good 3113510400 269 p269 = true := by decide +kernel
def p270 : List ℕ := [6, 10, 14, 18, 27, 30, 36, 39, 45, 50, 54, 60, 70, 72, 75, 78, 81, 88, 90, 105, 108, 110, 120, 126, 130, 135, 140, 144, 150, 160, 162, 165, 180, 182, 189, 192, 195, 198, 200, 210, 216, 220, 225, 231, 234, 240, 243, 252, 256, 260, 264]
theorem o270 : good 3113510400 270 p270 = true := by decide +kernel
def p271 : List ℕ := [1, 7, 11, 15, 28, 40, 55, 63, 91, 96, 117, 128, 143, 154, 175, 180, 208, 216, 231, 243, 256, 260, 264, 270]
theorem o271 : good 3113510400 271 p271 = true := by decide +kernel
def p272 : List ℕ := [2, 8, 12, 16, 20, 32, 48, 52, 56, 64, 72, 77, 80, 90, 96, 104, 110, 112, 128, 132, 140, 144, 160, 162, 168, 176, 182, 192, 195, 200, 208, 216, 220, 224, 240, 252, 256, 260, 264, 270]
theorem o272 : good 3113510400 272 p272 = true := by decide +kernel
def p273 : List ℕ := [3, 9, 13, 21, 30, 33, 39, 42, 48, 63, 65, 75, 78, 81, 84, 91, 105, 108, 117, 130, 143, 156, 165, 168, 182, 189, 192, 195, 198, 208, 210, 225, 231, 234, 240, 243, 252, 260, 264, 270]
theorem o273 : good 3113510400 273 p273 = true := by decide +kernel
def p274 : List ℕ := [1, 4, 10, 14, 18, 22, 40, 50, 54, 64, 66, 99, 112, 120, 130, 144, 154, 162, 175, 208, 210, 220, 224, 234, 252, 256, 260, 264, 270, 273]
theorem o274 : good 3113510400 274 p274 = true := by decide +kernel
def p275 : List ℕ := [2, 5, 11, 15, 32, 35, 44, 50, 55, 65, 75, 77, 80, 99, 100, 110, 132, 135, 140, 143, 165, 175, 176, 195, 198, 200, 210, 220, 225, 231, 240, 243, 260, 264, 270, 273]
theorem o275 : good 3113510400 275 p275 = true := by decide +kernel
def p276 : List ℕ := [1, 3, 6, 12, 16, 20, 24, 33, 36, 42, 45, 52, 56, 60, 66, 78, 81, 84, 96, 100, 108, 120, 126, 132, 144, 150, 156, 168, 176, 180, 192, 195, 198, 210, 216, 220, 224, 231, 234, 240, 243, 252, 256, 260, 264, 270, 273, 275]
theorem o276 : good 3113510400 276 p276 = true := by decide +kernel
def p277 : List ℕ := [2, 4, 7, 13, 21, 25, 52, 77, 88, 112, 117, 160, 165, 189, 200, 225, 252, 256, 264, 270, 273, 275]
theorem o277 : good 3113510400 277 p277 = true := by decide +kernel
def p278 : List ℕ := [3, 5, 8, 14, 18, 22, 26, 35, 44, 54, 70, 78, 80, 96, 110, 128, 135, 143, 150, 168, 182, 198, 200, 208, 224, 234, 243, 252, 256, 260, 264, 270, 273, 275]
theorem o278 : good 3113510400 278 p278 = true := by decide +kernel
def p279 : List ℕ := [4, 6, 9, 15, 27, 36, 39, 45, 48, 54, 55, 63, 81, 84, 90, 99, 104, 117, 135, 144, 162, 175, 180, 189, 195, 198, 216, 224, 225, 231, 234, 240, 243, 252, 264, 270, 273, 275]
theorem o279 : good 3113510400 279 p279 = true := by decide +kernel
def p280 : List ℕ := [5, 7, 10, 16, 20, 24, 28, 40, 55, 56, 60, 64, 70, 72, 80, 88, 91, 100, 104, 105, 112, 120, 126, 130, 140, 150, 154, 160, 168, 175, 176, 180, 189, 192, 200, 208, 210, 216, 220, 224, 225, 240, 252, 256, 260, 264, 270, 273, 275]
theorem o280 : good 3113510400 280 p280 = true := by decide +kernel
def p281 : List ℕ := [1, 6, 8, 11, 21, 25, 50, 56, 65, 81, 99, 105, 176, 182, 200, 216, 225, 231, 256, 260, 270, 273, 275, 280]
theorem o281 : good 3113510400 281 p281 = true := by decide +kernel
def p282 : List ℕ := [2, 7, 9, 12, 18, 22, 26, 30, 39, 42, 48, 66, 72, 84, 90, 100, 117, 120, 126, 128, 132, 150, 154, 156, 162, 165, 182, 192, 198, 210, 216, 234, 240, 243, 252, 256, 260, 264, 270, 273, 275, 280]
theorem o282 : good 3113510400 282 p282 = true := by decide +kernel
def p283 : List ℕ := [3, 8, 10, 13, 27, 40, 52, 63, 75, 88, 91, 108, 140, 143, 175, 192, 195, 208, 220, 231, 243, 256, 270, 273, 275, 280]
theorem o283 : good 3113510400 283 p283 = true := by decide +kernel
def p284 : List ℕ := [4, 9, 11, 14, 20, 24, 28, 32, 44, 50, 60, 64, 84, 104, 108, 128, 130, 140, 144, 154, 156, 176, 180, 200, 220, 224, 234, 240, 252, 256, 260, 264, 270, 273, 275, 280]
theorem o284 : good 3113510400 284 p284 = true := by decide +kernel
def p285 : List ℕ := [5, 10, 12, 15, 21, 25, 33, 42, 45, 54, 60, 65, 75, 77, 90, 96, 105, 110, 117, 120, 135, 150, 165, 168, 175, 180, 189, 195, 208, 210, 220, 225, 231, 240, 243, 252, 260, 264, 270, 273, 275, 280]
theorem o285 : good 3113510400 285 p285 = true := by decide +kernel
def p286 : List ℕ := [6, 11, 13, 16, 22, 26, 30, 52, 55, 66, 70, 78, 88, 91, 104, 110, 126, 130, 132, 143, 154, 156, 160, 176, 182, 195, 198, 208, 216, 220, 231, 234, 256, 260, 264, 270, 273, 275, 280]
theorem o286 : good 3113510400 286 p286 = true := by decide +kernel
def p287 : List ℕ := [1, 7, 12, 14, 27, 35, 44, 56, 63, 77, 105, 112, 143, 144, 175, 182, 210, 224, 231, 243, 252, 260, 273, 275, 280, 286]
theorem o287 : good 3113510400 287 p287 = true := by decide +kernel
def p288 : List ℕ := [2, 8, 13, 15, 18, 24, 28, 32, 36, 45, 48, 54, 63, 64, 72, 78, 80, 88, 90, 96, 99, 108, 112, 120, 126, 128, 132, 144, 156, 160, 162, 168, 176, 180, 189, 192, 198, 200, 208, 210, 216, 224, 225, 234, 240, 243, 252, 256, 260, 264, 270, 273, 275, 280, 286]
theorem o288 : good 3113510400 288 p288 = true := by decide +kernel
def p289 : List ℕ := [1, 3, 9, 14, 16, 25, 33, 55, 64, 65, 81, 91, 100, 135, 154, 189, 198, 208, 224, 225, 234, 256, 264, 273, 275, 280, 286, 288]
theorem o289 : good 3113510400 289 p289 = true := by decide +kernel
def p290 : List ℕ := [2, 4, 10, 15, 20, 26, 30, 50, 56, 65, 66, 70, 80, 90, 108, 110, 128, 130, 140, 150, 160, 162, 180, 182, 200, 210, 220, 224, 225, 234, 240, 260, 264, 270, 275, 280, 286, 288]
theorem o290 : good 3113510400 290 p290 = true := by decide +kernel
def p291 : List ℕ := [3, 5, 11, 16, 18, 21, 27, 35, 39, 48, 60, 66, 75, 81, 91, 96, 99, 126, 135, 156, 165, 192, 195, 200, 210, 216, 225, 231, 243, 252, 256, 264, 270, 273, 275, 280, 286, 288]
theorem o291 : good 3113510400 291 p291 = true := by decide +kernel
def p292 : List ℕ := [4, 6, 12, 22, 28, 32, 36, 40, 52, 72, 84, 100, 110, 112, 117, 130, 132, 160, 162, 175, 180, 182, 192, 208, 220, 240, 252, 256, 260, 264, 270, 280, 286, 288]
theorem o292 : good 3113510400 292 p292 = true := by decide +kernel
def p293 : List ℕ := [5, 7, 13, 18, 20, 33, 50, 77, 104, 117, 128, 143, 150, 165, 176, 189, 216, 243, 260, 273, 275, 280, 286, 288]
theorem o293 : good 3113510400 293 p293 = true := by decide +kernel
def p294 : List ℕ := [6, 8, 14, 21, 24, 30, 42, 54, 60, 63, 70, 78, 84, 96, 99, 105, 112, 126, 132, 140, 144, 150, 154, 162, 168, 182, 189, 195, 198, 210, 216, 224, 231, 234, 240, 252, 264, 270, 273, 280, 286, 288]
theorem o294 : good 3113510400 294 p294 = true := by decide +kernel
def p295 : List ℕ := [7, 9, 15, 20, 22, 25, 35, 39, 52, 55, 64, 70, 75, 100, 120, 130, 135, 160, 165, 175, 195, 220, 225, 231, 240, 243, 256, 260, 270, 273, 275, 280, 286, 288]
theorem o295 : good 3113510400 295 p295 = true := by decide +kernel
def p296 : List ℕ := [8, 10, 16, 21, 26, 32, 36, 40, 44, 56, 65, 72, 80, 88, 96, 104, 120, 128, 140, 156, 168, 176, 192, 200, 208, 216, 224, 231, 240, 252, 256, 260, 264, 270, 275, 280, 286, 288]
theorem o296 : good 3113510400 296 p296 = true := by decide +kernel
def p297 : List ℕ := [9, 11, 22, 24, 27, 33, 45, 54, 63, 66, 72, 77, 81, 99, 105, 108, 117, 132, 135, 143, 154, 162, 165, 180, 189, 192, 198, 216, 220, 225, 231, 234, 243, 252, 264, 270, 273, 275, 286, 288]
theorem o297 : good 3113510400 297 p297 = true := by decide +kernel
def p298 : List ℕ := [1, 10, 12, 18, 25, 28, 42, 55, 64, 78, 88, 90, 100, 130, 144, 154, 168, 198, 208, 210, 220, 234, 243, 256, 270, 273, 280, 286, 288, 297]
theorem o298 : good 3113510400 298 p298 = true := by decide +kernel
def p299 : List ℕ := [2, 11, 13, 24, 26, 35, 39, 56, 65, 75, 91, 99, 104, 110, 117, 143, 156, 182, 189, 195, 200, 208, 224, 234, 243, 260, 264, 273, 275, 286, 288, 297]
theorem o299 : good 3113510400 299 p299 = true := by decide +kernel
def p300 : List ℕ := [3, 12, 14, 20, 25, 27, 30, 36, 40, 44, 48, 60, 66, 75, 80, 84, 90, 100, 105, 108, 120, 132, 135, 140, 144, 150, 156, 160, 165, 168, 180, 192, 195, 200, 210, 216, 220, 225, 234, 240, 252, 256, 260, 264, 270, 273, 275, 280, 286, 288, 297]
theorem o300 : good 3113510400 300 p300 = true := by decide +kernel
def p301 : List ℕ := [1, 4, 13, 15, 21, 26, 28, 45, 70, 77, 81, 91, 112, 126, 175, 189, 210, 220, 224, 231, 256, 273, 275, 280, 286, 288, 297, 300]
theorem o301 : good 3113510400 301 p301 = true := by decide +kernel
def p302 : List ℕ := [2, 5, 14, 16, 22, 27, 32, 42, 50, 77, 78, 104, 110, 120, 126, 140, 162, 176, 182, 192, 198, 224, 225, 252, 260, 270, 275, 280, 286, 288, 297, 300]
theorem o302 : good 3113510400 302 p302 = true := by decide +kernel
def p303 : List ℕ := [3, 6, 15, 28, 30, 33, 39, 60, 63, 72, 78, 105, 108, 128, 135, 143, 160, 168, 175, 195, 198, 225, 231, 240, 243, 264, 270, 273, 275, 288, 297, 300]
theorem o303 : good 3113510400 303 p303 = true := by decide +kernel
def p304 : List ℕ := [4, 7, 16, 18, 24, 40, 44, 48, 52, 64, 70, 80, 84, 88, 96, 104, 112, 128, 144, 150, 154, 160, 176, 192, 200, 208, 216, 220, 224, 234, 240, 252, 256, 260, 264, 280, 286, 288, 297, 300]
theorem o304 : good 3113510400 304 p304 = true := by decide +kernel
def p305 : List ℕ := [5, 8, 25, 30, 32, 35, 45, 65, 80, 81, 105, 110, 130, 140, 143, 162, 165, 175, 195, 200, 224, 225, 240, 260, 270, 273, 275, 280, 297, 300]
theorem o305 : good 3113510400 305 p305 = true := by decide +kernel
def p306 : List ℕ := [6, 9, 18, 20, 26, 33, 36, 42, 50, 54, 63, 66, 72, 75, 81, 90, 96, 108, 117, 126, 130, 144, 150, 156, 162, 176, 180, 189, 198, 210, 216, 225, 231, 234, 240, 243, 252, 256, 264, 270, 273, 280, 286, 288, 297, 300]
theorem o306 : good 3113510400 306 p306 = true := by decide +kernel
def p307 : List ℕ := [7, 10, 21, 27, 32, 55, 64, 91, 99, 112, 132, 175, 195, 208, 216, 243, 252, 275, 280, 286, 297, 300]
theorem o307 : good 3113510400 307 p307 = true := by decide +kernel
def p308 : List ℕ := [8, 11, 20, 22, 28, 33, 35, 44, 48, 52, 56, 65, 77, 84, 88, 100, 108, 110, 126, 128, 132, 140, 143, 154, 165, 168, 176, 180, 182, 198, 200, 208, 220, 224, 231, 243, 252, 256, 260, 264, 273, 275, 280, 286, 288, 297, 300]
theorem o308 : good 3113510400 308 p308 = true := by decide +kernel
def p309 : List ℕ := [1, 9, 12, 21, 36, 39, 45, 66, 75, 78, 84, 99, 117, 120, 144, 165, 189, 192, 210, 225, 231, 234, 243, 264, 270, 273, 288, 297, 300, 308]
theorem o309 : good 3113510400 309 p309 = true := by decide +kernel
def p310 : List ℕ := [2, 10, 13, 22, 24, 30, 35, 40, 50, 54, 70, 90, 100, 110, 112, 128, 130, 135, 150, 154, 156, 160, 175, 180, 182, 198, 200, 210, 220, 240, 256, 260, 270, 275, 280, 286, 288, 297, 300, 308]
theorem o310 : good 3113510400 310 p310 = true := by decide +kernel
def p311 : List ℕ := [3, 11, 14, 25, 36, 55, 77, 80, 91, 135, 143, 168, 176, 220, 231, 234, 256, 275, 286, 297, 300, 308]
theorem o311 : good 3113510400 311 p311 = true := by decide +kernel
def p312 : List ℕ := [4, 12, 15, 24, 26, 32, 39, 42, 48, 52, 56, 60, 72, 78, 81, 88, 96, 104, 112, 117, 120, 130, 132, 144, 150, 156, 162, 168, 180, 182, 192, 195, 200, 208, 216, 224, 231, 234, 240, 252, 256, 260, 264, 270, 273, 280, 286, 288, 297, 300, 308]
theorem o312 : good 3113510400 312 p312 = true := by decide +kernel
def b03 : Atlas := ⟨3,0x20240282048222200209020202021200a00208208200280242020202048200222209020a0120200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000404805042100440004000040100500014200045100021400050040100001000110042105009010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900a085008888040040880080a00028809002004808a0002808008810010088880508280480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120141024101100904820104004020110004104100044020100104020904804404120414024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024028200022220020802220202020002000208820002000202020222008200222200020a01200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004805042100404000000c00000104010400100000400104010400000180000010100421050090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100a0852088880082010882008480080090882088480080090802088402080088882508280400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002014102400100080400100500400000010004010004000000100500400100800400120414020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002821082222002010202020202000202002000200202000202020202040200222208420a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005040904004004120404100120810004101104404100040824004101024100100104810500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a08020888800800008008000802840028000000a0010a008000800800008008888200828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141084110000104031004010000500005004010050000500004010046010400004410841400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008214822220120806020a02824022020a20020022820220120a0282030082402222094208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004290444000012004404012001040004500200510001040024010110024000011104a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008520888800820088000080000880000a008802800008800008000088020800888825080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a4111100904000104004100400024144000114120001004100104000104804444128400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014822220020006220a020240230202088020088202062012020282230002002222094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029044440201004000405000100040001020204000100040005010001004020111104a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000520888804824088820024800880800820800820800808800920020888120900888825000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024111100004011005000000008004040100040101000800000005004401000044441200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000822220020002220202120082020a0002202200028202080242020222000200222208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444402412084410052481400094010442110401480014092500411082412011110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088880480008880802000080080880008008000880800800020080888000900888800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011110010481010401002041800414001000400141000c102004010404090400444400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002220120906220a028240220242280200200200a2120220120a02822304824022200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444004100040140104010000101100005000044040000401040140100041001110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800820188828084002880008820480a809020880008a001080a088c0208008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110090482010500490010010404400015400011010400400490050402090480440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002012090222020202000302422002000a8002002212060002020202220482402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040241004001005008104000011040005000104400001040805004001004120100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048241888280a0902840820800884820908800820810a048280a088c1209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009040310050148001080050440100401004011050008400094050046010480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001208022202028200820202000320020200260002020208020a0202220082400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024120c44100104014404904100000104000004104901140104004111824120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004824088808080900800008a00880800008088028800008048080808881209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104811104014100410024040080140001400801012004100414010444090400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906220a02920023024a2082212a0202a4220822920620024a02822304800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120c441401000102040411000015000540000441010204000401411182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241888280808028800008000808a00028808000800008a008080a088c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083110500492050010414418084402011080c114104005024900504460800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106220a020200a2020a08020022020202200200828202280202028223040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c441405200146008401004011040104401004010803140025014111800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001888280a49008809208208808808008088088208248088049280a088c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031105014000410005140000844000001108000145000410001405044600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a028240a20202080320020202020200260082020228120a02822000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000441405248140041041040041008508041001041041001409250141100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008280a48008c0908a20480a0080a808028090228848188009280a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105014100410104040090050000500005004801010404100414050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a02924022020a20820122824222120a24020822820220124a028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001405048102001411040011000104000440010441400204090501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280a080288082880008488000888800089080008a0808a008280a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010149205081251441109441004210041148441145240850249404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029200a302022803000a024222221202800600a2020628024a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005240144001051024005000100040005001204504001140125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4902880928a2088082080098c8008208088228a4808a04928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014920518005044000140001000004000140001105000c502494000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009240a302422082210a020282220a020284220822120628124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248144049051060245048140201409051203045049011409200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049028c0808a00880a2000890884880022808802880818a0490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001205101040441100500204100041020050044110104045024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a2024a20822022824222020222120a202208229202281000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008146049411004211040500603005010442100441490314080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c0828800c808800028880088a000088098008a0818a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005181251441001441001201040240041140041145240c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3020a2802202a020202220222020202a02200a28206280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004604145102405500850c002001850805501204514103100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0928a20884aa090290c820984a0482a9088228a4818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018125144080054001101005004044001500081145240c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001024a28832022820282120202420a020a202608a292040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004945104025104014424104121140104520104514900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928a20880a809088080489008088480a8088228a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125144190854100431004010046100415084c11452400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a28832122820226021a22c20322020a242608a2900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000945104401100050044240121100500044011045148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a20c8088080a88c0008800188a808088098228a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114411094412150090412410480542411484411440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002882212a0202a6220a020282232a0202a42208a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005106405500014400040d81000114000550130450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220c84aa090888886092483088888482a90982200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419015400141180d10204580c4140015404c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083202a8242a2220202520202222a120aa026080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006425504814844104525104110940905521300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c84aa08088888088202088088888082a909800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019095410041010c030006018404100415484c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001212a824226320a26820b22826322120aa42400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004255048500401401850c0140100509055210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa080a98882889421488a088ca8082a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095412152090510490490450482542415480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a8202a2221226028a032242222a020aa400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055040544201045010405104021150105500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a090a98c8288b08208688a098ca8482a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001412153100d0148471094058046542414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008242a22202228207020a2202222a12080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004854c6430490512450490613195090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a88c848880a0882808890988a8480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001215111040161440114340104445424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a6320a26928e238a4b2282632a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000854c4434010116034404016111950800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98886899082888a084c8b088ca8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001531905124945104514924504c654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6321a22428222220a1222c263280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c641445a1184710c42d1141319000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c8289a482c8a89a092c8a098c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003190d13404501540510164584c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321a22c20622aa23021a22c2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064344da512415412452d9161300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048688a4a188ca988c29288b0900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d1161468145140b1434458400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26928b22a22a268a4b22c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344d051403505601450591600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689b0a3888a8a888e286c8b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113694790c525184f14b64400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d28b23222226268a5b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004da51c4510504511c52d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4a2c8a89ac8a89a296c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003694511d405015c4514b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d28e23aa6232ae238a5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a51e455492495513c528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a3c8ea88888ab89e290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001479155148945544f1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f22aa6b26b2aa278800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4754d421595713c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c8ea8a8d8a8ab89e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000391d535924d655c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123aa2b2226a2ae2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047545465315157100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea9acdad9acab800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d535135645655c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa6a32aa62b2ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054d64d759359500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029ac8afa89aca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135995754cd6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b36baeb66b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d66d5dd5b35800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cdaaaaad9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b5d75d6cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136beabeb640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d7d55f5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005afbaefad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035f7577d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000beeabbe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dd75df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bafaef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000375fd760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebfeb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7ff5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fffa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v03 : List (List ℕ) := [p14,p16,p18,p20,p22,p24,p26,p28,p30,p32,p34,p36,p38,p40,p42,p44,p46,p48,p50,p52,p54,p56,p58,p60,p62,p64,p66,p68,p70,p72,p74,p76,p78,p80,p82,p84,p86,p88,p90,p92,p94,p96,p98,p100,p102,p104,p106,p108,p110,p112,p114,p116,p118,p120,p122,p124,p126,p128,p130,p132,p134,p136,p138,p140,p142,p144,p146,p148,p150,p152,p154,p156,p158,p160,p162,p164,p166,p168,p170,p172,p174,p176,p178,p180,p182,p184,p186,p188,p190,p192,p194,p196,p198,p200,p202,p204,p206,p208,p210,p212,p214,p216,p218,p220,p222,p224,p226,p228,p230,p232,p234,p236,p238,p240,p242,p244,p246,p248,p250,p252,p254,p256,p258,p260,p262,p264,p266,p268,p270,p272,p274,p276,p278,p280,p282,p284,p286,p288,p290,p292,p294,p296,p298,p300,p302,p304,p306,p308,p310,p312]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas03 : AtlasOK 3113510400 310 0 b03 :=
  mkAtlas v03 (by decide +kernel) (by decide) (by decide)
def b04 : Atlas := ⟨4,0x20240080100002000009002000000000020200000101000000000010024000010000200400901000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004048040009040000201208001000048000008000040000048000200041201000008240008048080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009002084000008040000008080040000400000000008000080040400000080400000841002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200010a4010000100030000010800008024000090040000420000030002000020094200012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024020014820000120104000000900001020200010102000024000000820120000104a00100900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004805042800040000020440100000800200000000000100040000200881000000800050828048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100a005008800040200800080841020000008004000001020840400040100800044028014020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400a41001008048211000041201000240400809000201208000221048040200209400a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002821480220012010420000010000100420000010802000020000010820120011004a105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005042800400020000004000000800400800102000400800400000080000010000800508280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a085208088040041008200848000001008000040200000048401040208008044041284140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001410a0101000004030001004020000000040000800000001008020003008000020201420a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082140020201001020008000000810000000300000002040000004001020020101000a10400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429044040240208401400208042048001000200048108041000a00841009008088250800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085200080040040080080048000400000004800000008000480040040080080040012840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a4011000000820100010000410000000000000000020800020002010400000220094200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014820020120906020000904021000800020100004002100824000101824120100104a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029040440000008000004008000008400000000008400000400800000400000088082500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001208800048041080200a40000c010000048480000200c000094010042080480004412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004110100904820005004920400120100080040020120008124802800104824020220800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000822200100100020200000021000008010002004000021000000101000200200111040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004440020100c00000004800000800002000100000400000480000000c02010008880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888804824100000004900080820020004800100104040024800000020904804444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111100900021004010800008021000000840000021004000042008021000240222200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002220100102000202800081000000010102020000000204000501000102002011100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444024120804000120804000904004020100800824000804120000804120900888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008804024088000004102040808200000000000104040810208000004409008044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100800830000000100510000000010000020000000022802000000030400402200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020120904220802124021004020810100020204100802100921004110824120100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004024020840040100800600901002000000010020240180040200800841009008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004804180800004000080008000400000000800040004000080000406080480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000904830104000820000120004100100020020800120000104000820304824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120904200200120081000020010108004202001000020401200100108241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024120c401004208142048010004204008108002004810a0410802008c12090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000824100828024100800920000c0402010080c000124004020900504020904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104821101000020018001004000000000000008020006001000020221048200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906000002104003000800012100000002120000400300082100000182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120c041001248100009440000040048008000008a400020492002080c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241880280840008401082008042000001080401042008400084050046090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008310010140200001001000800100000200040020020000100a0200230400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006220800924003024028812120800004121204500903000924004111800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c440400008002008010000010008400200000200401000400008088c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000188800084802040020020400080102004000810010008100484000446000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011104014920108025004100804120120804020802900420124a00822200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a0090000102020001012000000000120200010102000024014110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004414042081040080400640100080040020098008040082041080a088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000828024900840100a00804080800004040804014020084024900504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105000920408024040010004021021008002000809004081240028200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a021040a30042008121000000840000021204010803140821014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001405248040048001020240008048040009010200048008049280a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280a41000c0000800000200808004040100000040000c002094050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010148204100200401801100004308000220060080100208104a02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029240a10248000301288040201008045203000049021409250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005248042008401004214008008400400a10802008401080492800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49020c08000004800a000808404001400480000040c102494000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014920118124100000804120420108120804000020920620124a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000924001000208030100000020301000000203004100020009240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024810600900002004004800000000480080100002401820490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000902840928820484a009001848600240148481045240850240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001205081210400800500010200010200028004008212042812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a3004020010102800080201004000502020010080314080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014604905104020100844820104884020100822824818a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c012820040480010a004848014200048080105200c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005180210040908401005300000328020084240802100628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a30248208301020240241000209009010203041049031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046048450000001008004403008800402000000288481880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0900200c84000000084048084000000084c0100240c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018124104100900021021900026102100024020820920600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a088121080202842010201085010042120441490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049400024004008140040000800a040080090000a480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928820c0482010090486018482402010480c104524000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125140180040020030809024043001000800600a29200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a280121220042020008004001010801121200514800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001451064251048108601448a01842048229098228a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a2040428000080c04800480c0400005080811450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011440908140200201081320420100100a042408a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028830120824006120024900121800904120304500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005106025000840800200480100040840029018228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220c8428080210c0600b40180c2100405084c11000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190914120120805024902804120120a24260800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832108800200121204008121200100044213040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006420400810c20004084080010c20400810980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c84820908904040914a2408082442410484c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019094012142100c03084300c0210a1200a4260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212a0040a2101202c00d012021140801521000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004255048048242009a016401090480482a908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa010808c04080400804080c404201548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000954021430000022102110000030a100aa40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8240a43218061285218061309409055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055048448402409810206409008488482a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a09021848401140300a2008486102415000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014120130904122807805120824320120a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000824204301200520301280120308109040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004850c60100ca1084214c02018c2848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a9048689240048009245848254240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001215219090220060180110242612a12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a6101022500703802910202195080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054c243049a40a014096483090ca8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98c06808421484a10840580c6540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015318090360028005001b0240632a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6321824920903024124906131940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c642448810c0300c204489098c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c8401948140480a04a60084c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001190c1369469084258a5b20c26200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321a04d083010203042c8161300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064340ca0180400806014c0b09800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086893482c860184d04b2458400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d122943009024030a5122c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26508523084312842991600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344da41a410482096096c8b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289b423c0c8004c0f10b6450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011368038144308a07005b2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d20d21a2491612c12d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004da50e4250842909c296c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4a140c288450c0a14b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001694691c124920e258a5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d28f01a023101603c52c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000251e0650d02c2981e290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c86292cd25184f14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000147909121021224278a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f23086132184313c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4704d2492c8389e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c8e812c48d205c4f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191d4318b4630ae2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023aa4934b2495710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000475486685984ab880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea98458688655c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5349b4b64b2ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa6b14b4a359540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054d62c78d1aca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029acd2792cd650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001359a1b6166b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b361ce1b3580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000566d2cd2d9a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cdad32d6cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b5e31eb6600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036be49f5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d7d86fad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afb877d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f74bbea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000beeb5df4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dd7aef8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bafd77000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000175feba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebff5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057ffa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v04 : List (List ℕ) := [p13,p15,p17,p19,p21,p23,p25,p27,p29,p31,p33,p35,p37,p39,p41,p43,p45,p47,p49,p51,p53,p55,p57,p59,p61,p63,p65,p67,p69,p71,p73,p75,p77,p79,p81,p83,p85,p87,p89,p91,p93,p95,p97,p99,p101,p103,p105,p107,p109,p111,p113,p115,p117,p119,p121,p123,p125,p127,p129,p131,p133,p135,p137,p139,p141,p143,p145,p147,p149,p151,p153,p155,p157,p159,p161,p163,p165,p167,p169,p171,p173,p175,p177,p179,p181,p183,p185,p187,p189,p191,p193,p195,p197,p199,p201,p203,p205,p207,p209,p211,p213,p215,p217,p219,p221,p223,p225,p227,p229,p231,p233,p235,p237,p239,p241,p243,p245,p247,p249,p251,p253,p255,p257,p259,p261,p263,p265,p267,p269,p271,p273,p275,p277,p279,p281,p283,p285,p287,p289,p291,p293,p295,p297,p299,p301,p303,p305,p307,p309,p311]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas04 : AtlasOK 3113510400 310 0 b04 :=
  mkAtlas v04 (by decide +kernel) (by decide) (by decide)
def b05 : Atlas := ⟨5,0x20240282108022000200002008028000a100022880010a000280200800008000880210828048080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004805042804444020020440040500014404801002404500014040044080080444402841402400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900a081208088048241008200201008800208208002201008008201048240220209020a0120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120141000111100104011101010100010001044100010001010101110041001111000105009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024028210802020000006000000820082000800002000820082000000c00000080802108280480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000805042904444004100844100424004004844104424004004840104420104004444128414020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100a08120008004020008028020000000800200800200000008028020008040020009020a01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141084111100100810101010100010100100010010100010101010102010011110421050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028204820020020902020800904080020808822020800204120020808120800800824082800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005040104444004000040040004014200140000005000850040004004000040044441004140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0842088000082018802008000280002802008028000280002008023008200002208420a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410a4111100904030105014120110105100100114101100905014101804120111104a10400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214822200000900220200900082000228010028800082001200808801200000888250800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042904444004100440000400004400005004401400004400004000044010400444412840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008520888804820000820020802000120a200008a09000080208008200008240222209420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a411110010003110501012011810104401004410103100901014111800100111104a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148222201008020002028000800200008101020000800200028080008020100888825000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029044440241204441001240044040041040041040040440049001044409048044441280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001208888000200880280000000400202008002008080040000000280220080002222090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041111001000111010109004101050001101100014101040121010111000100111104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000222201209042208029240a0004a008221088200a4000a049280208841209008888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044440240004440401000040040440004004000440400400010040444000480444400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008888008240808200801020c0020a0008002000a080060810020082020482002222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011100904831105014120110121140100100100510901100905014111824120111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002220020800200a00820080000808800028000220200002008200a00800208008880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044004100c44140420014400044102405404810440004500084050446010400440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008804824100828024800800820220000aa0000880820020024802820104824022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100904811101010100018121100100054001001109030001010101110241201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020120802000802804082000008820002800082200000820402802000802090080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024120c441405048142041040044241048440041040850241405044609048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048201880280a400084002822008020080200882800420004a0280230082400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009040111010141004101010001900101001300010101040105010111004120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001209062208008200a2024820800000820000020824808a0082002088c1209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241204440404048040000450044040000404401440000402404040444090480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008240888200a0802080120200400a0000a0040080900208020a0082220482000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004831105014900118125104110950101521104114903100125014111824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906220a0080008102020880000a8002a0000220808102000200a088c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120c44140404014400004000404500014404000400004500404050446090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004188828024902800820a20c042201008840608a0820028124802822304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000831105010100510105040100110101011001004141011401010141118200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006220a029000a30042008020088200822008020084018a001280a088c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c441405248044049041044044040040440441041240440249405044600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001888280a0002080028a00004220000008840000a2800208000a028223000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105014120510101040190010101010100130041010114090501411000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a029240a0020820820020804284020800820820800a049280a0880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004140524004604845102405004054040140481144240c400494050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008280a08020808202004802800028000280240080820208020a0282000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005014920110105104100914121110905120104114101100925014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a02824081000a08820008800082000220008220a00102048280a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001405040144041440004244000444400044840004504045004140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080a4902840928a20884a208021080208a42208a2920428124a020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149005181011401800501211111090140030051010314012500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029200a20008288120028000800200028009022820008a0092800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000524814404945104404104004c640041040441145240450249400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49028c0028220000a00008000020000a0000882800628124a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049205181211041108501014111050101421104110903140924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001240a20248288301228240a0100a04828901822824808a04900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024814604045004405100044844244001140440144040c502480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009028808202208802801020800208100280220880820228120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000205101251041101141211101011109051011041149011408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a3024a08802108820280301802808221080220a4818a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014604144006404400014440044500004404c0045040c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c0928a20800a208009008201200208a00208a2920628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000518105140110150101011101110101015011005141031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023020a2881202a804286001000c28402a8090228a081880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000604945104425504814864104c250241548441145240c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0928a204002a000880802802022000a800408a29206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008125144190114101410901012105010510130451490200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a288201288200a2120820908a008229008228a4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004945104405404844040244804044240540441145240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928a20c842a08021880200802308020a842608a29200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002514419091410113010d116101910105121304514800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a28822008800280221200908802800220088228a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001451064044040544600044000c4540404404c11450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a20884a2090a80482092082402a1208a42208a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014411095010153110501014111950101521104500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002883202a8000a2000206c080008a0002a8098228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110642550484444430492418444442415484c110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c80aa000a08c06881022c0620a000aa0260800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419015412151110101290101111509055013040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003212a8240a4220822928820884a0482a9098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064255040444440441010440444440415484c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c84aa08020808601800300c20208020aa42600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009095412113190513410591413191090552120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212a824280200a00c28600a008028482a9080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025504054c441444a10a4450446540415480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa090a90482882482482282412a120aa400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095410151110913014501912111150105520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8202a21008228082028820108a8082a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001504854c64144584104344504c654241500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a090a9880680a423884a02c0232a120a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041215111011141038105110111150904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242a632182482892282483098ca8480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000485446424440504414044484c45424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a8888200b0a2008a1a0082222a1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002153190513494711c5259141319508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a6221a00808b01a20200b088ca840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054c44344c8414445042645844654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98c828924a288228a492282632a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053190d112141111105091161319400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026320a22d08c2388621688a098c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c64144d24164544d04964504c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c8689a02280aa02880b22c26300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190d116103115511810d11613000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321a26d28920aa092296c8b09800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000243445250c4654c461494458480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008688b0a340a28a058a1a22c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d134945915115134525916000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26828a01a82b00a282c8b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344d851c44545444714364580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089b4a3c862928c278a5b220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001369459191111313452d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d28e2288282288e296c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da5164544d64544d14b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4a288ea0280ae228a5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000694711d531195711c52c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000528f22aa4924aa89e29400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000251e4754444455c4f148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c8aa8a44a2aa278a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004791553593595513c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f23aa6a10acab89e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4754546c5455c4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8ea9ac926b2ae2700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091d515911351571200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023aa2a3298a8ab880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000754d66d6cd655c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea9a89ab22b2ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5351955315956000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6b26bac9aca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d6457d44d6500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009accabaa66b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000359b5d75b35800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b36aeead9ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000166d55556cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdaebaeb660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b5f55f5b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036beaafad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7dd77d680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afbabbeb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f755df4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eebaef8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dd7d778000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bafebb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075ff5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bffac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v05 : List (List ℕ) := [p12,p14,p16,p18,p20,p22,p24,p26,p28,p30,p32,p34,p36,p38,p40,p42,p44,p46,p48,p50,p52,p54,p56,p58,p60,p62,p64,p66,p68,p70,p72,p74,p76,p78,p80,p82,p84,p86,p88,p90,p92,p94,p96,p98,p100,p102,p104,p106,p108,p110,p112,p114,p116,p118,p120,p122,p124,p126,p128,p130,p132,p134,p136,p138,p140,p142,p144,p146,p148,p150,p152,p154,p156,p158,p160,p162,p164,p166,p168,p170,p172,p174,p176,p178,p180,p182,p184,p186,p188,p190,p192,p194,p196,p198,p200,p202,p204,p206,p208,p210,p212,p214,p216,p218,p220,p222,p224,p226,p228,p230,p232,p234,p236,p238,p240,p242,p244,p246,p248,p250,p252,p254,p256,p258,p260,p262,p264,p266,p268,p270,p272,p274,p276,p278,p280,p282,p284,p286,p288,p290,p292,p294,p296,p298,p300,p302,p304,p306,p308,p310]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas05 : AtlasOK 3113510400 310 0 b05 :=
  mkAtlas v05 (by decide +kernel) (by decide) (by decide)
def b06 : Atlas := ⟨6,0x20240200048200001009040008000240000040000200000240001000209008000041200040240400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048010420000040200000040400200002000000000040000400202000000402000004208012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000085200800008001800000840000401200004802000021000001800100001004a10000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001201000a410000090082000000480000810100008081000012000000410090000082500080480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002402821400020000010220080000400100000000000080020000100440800000400028414024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080500280440002010040004042081000000400200000081042020002008040002201400a010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00520800804024108800020900800120200404800100904000110824020100104a005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001410a40110009008210000008000080210000008401000010000008410090008802508280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282140020001000000200000040020040008100020040020000004000000800040028414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050429040440200208041004240000008040000201000000242008201040040220209420a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0850080800002018000802010000000020000400000000804010001804000010100a1050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410a0010100800810004000000408000000180000001020000002000810010080800508200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214822020120104200a001040210240008001000240840208005004208048040441284000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429000400200200400400240002000000024000000040002400200200400400200094200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085200880000041008000800020800000000000000001040001000100820000011004a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a410010090483010000482010800400010080002001080412000080c1209008008250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148202200000040000020040000042000000000042000002004000002000000440412800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009044000240208401005200006008000024240000100600004a0080210402400022090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020880804824100028024902000900800400200100900040924014000824120101104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004111000800800101000000108000040080010020000108000000808001001000888200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022200100806000000024000004000010000800002000002400000006010080044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004444024120800000024800404100100024000800820200124000000104824022220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888804800108020084000040108000004200000108020000210040108001201111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011100800810001014000408000000080810100000001020002808000810010088800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002220120904020000904020004820020100804004120004020900004020904804440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044020120440000020810204041000000000000820204081040000022048040220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008804004180000000802880000000080000100000000114010000000182002011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100904821104010920108020104080800101020804010804908020884120900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020120104200200804003004808010000000080101200c00201004004208048040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024020c040000200004000400020000000040002000200004000020304024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048241808200041000009000208008001001040009000008200041018241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009048210010009004080001000808400210100080001020090008008412090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001209062008021040a10240080021020040840010024085020840100460904800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041208041401208040049000060201008040600009200201048028201048200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008241088080001000c0008020000000000000040100030008000101108241000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004830000010820018004000090800000010900002001800410800000c12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906020800924080004a20000020024004000004520001024900104060900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120c401404200042008410040210000008402008210042000420280230480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041880080a010000080080040008000010002001001000008050100118200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003110400492001812014409090400002090902280481800492002088c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006220200004001004008000008004200100000100200800200004044600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c440004240102001001020004008100200040800800408024200022300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888200a4900840128020804020900904020104014802100925004111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105004800008101000080900000000009010000808100001200a08800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a02104082004020032008004002001004c004020041020840504400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041401248042008050040204040000202040200a01004201248028200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008280049020401202000800201081080400100040480204092001410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050108205180210040908000004200000109020084018a041080a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0292402002400081012000402402000480810002400402494050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014052080060000400000100404002020080000020000600104a0280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080a4102080100200c00880002184000110030040080104082501000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014920508124000180944020100804022901800024810a0492800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292402100420080210a0040042002005084010042008402494000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005248106040000024005000404202000a00240000020608124a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49008c092080000402090210084090402000010490310092500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000492000800104018080000010180800000101802080010004920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012408300480001002002400000000240040080001200c102480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004814204944102425004800c243001200a42408229204281200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009028409082004002800081000081000140020041090214090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000205180201000808140004010080200028101000804018a04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a30248288201008042241008244201008041141240c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146009410020240008500242400a10002404008290062800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c0108020484200802980000194010042120401080314000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000518124104180810120120800104804808101820824818a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023024228000000804002201804400201000000144240c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006048010064200000004202404200000004260080120600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c092082080480010810c800130810800120104104903000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125044090840101421008100842808021090220a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a000120020040a0020000400502004004800052400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004944106024100804824300c24120100824060822920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928a00c0020010018404812021800800400300514900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002514009091002101000400200080840089090028a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a28832128824084300a24500c2102411484c114500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145102021400004060240024060200002840408a28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a204840a010010084099021008008050212045100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014418090412003090012480090c0048209018228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000288301280042040010024008002042001480c11400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011064214040108603005a00c0610802028426088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c848a0900904028124814020900905121304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190844001000909020040909000800221098200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032102004086100020420400086102004084c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064241048448202048a5120404122120824260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c84a0090a1080601842180601085090052130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109500205108090160068090108a0400a9080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212a824024121004d00b2008482402415484000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002550084046020402004020406202100aa40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa010a18000011081088000018508055200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015412052190c03094290c030984a0482a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a824224201204c08103204804244241540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001504810c242008a01805100424308120a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a090098482091403c0289041219009050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041210218090029018094009018408482000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242863008065084210a60100c6142400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004854824344920024004922c2412a12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a90c8481100300c008812130950900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002153080811280381c014881010ca84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6121824d20500a04b24184865400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054c603404210a425084202c0632a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98c0481b0014002800d8120319500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053190c12490481812092483098ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002632122440860180610224484c640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c64200ca40a024050253004263000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c8609b4a3484212c52d90613100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190d026841808101821640b09800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321a06500c020040300a60584c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043449a4164300c26825922c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000868914a1804812018528916100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d132842918421894214c8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26d20d20824104b04b64580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144da11e064002607885b2280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089b401c0a2184503802d9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013690690d1248b096096c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d2872128421484e14b640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da50a061442286050a5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4a348e092490712c52d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000694780d011880b01e29600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128f0328681614c0f14800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051e4314966928c278a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c8489081091213c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047918430990c2189e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f238269249641c4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e474096246902e27800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8ea18c5a318571300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d5249a5924ab8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023aa43342cc255c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000754c22c34432ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea9a4da5b259570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055358a5a51acaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6b163c68d6540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d6693c966b280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009acd0db0b3590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000359b0e70d9ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b3696696cd40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000166d6996b66800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdaf18f5b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5f24fad800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036bec37d6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7dc3beb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afba5df5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f75aefa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eebd77c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd7ebb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000baff5d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075ffae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bffd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017ffe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v06 : List (List ℕ) := [p11,p13,p15,p17,p19,p21,p23,p25,p27,p29,p31,p33,p35,p37,p39,p41,p43,p45,p47,p49,p51,p53,p55,p57,p59,p61,p63,p65,p67,p69,p71,p73,p75,p77,p79,p81,p83,p85,p87,p89,p91,p93,p95,p97,p99,p101,p103,p105,p107,p109,p111,p113,p115,p117,p119,p121,p123,p125,p127,p129,p131,p133,p135,p137,p139,p141,p143,p145,p147,p149,p151,p153,p155,p157,p159,p161,p163,p165,p167,p169,p171,p173,p175,p177,p179,p181,p183,p185,p187,p189,p191,p193,p195,p197,p199,p201,p203,p205,p207,p209,p211,p213,p215,p217,p219,p221,p223,p225,p227,p229,p231,p233,p235,p237,p239,p241,p243,p245,p247,p249,p251,p253,p255,p257,p259,p261,p263,p265,p267,p269,p271,p273,p275,p277,p279,p281,p283,p285,p287,p289,p291,p293,p295,p297,p299,p301,p303,p305,p307,p309]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas06 : AtlasOK 3113510400 310 0 b06 :=
  mkAtlas v06 (by decide +kernel) (by decide) (by decide)
def b07 : Atlas := ⟨7,0x240282140222201001022002028000a20240080120228000a020022040040222201420a012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004805040904044024120804100100804400104104001100804004100824120110104810500900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900a080008888008200888080808000800082208000800080808088802080088880008280480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001201410840101000000300000041004100040000100041004100000060000004040108414024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040282148222200208042208021200200242208221200200242008221008200222209420a0100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000805040900040020100040140100000004001004001000000040140100040200100048105008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a084208888008040808080808000808008000800808000808080808100800888821082800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001410241001001048101040048204001040441101040010209001040409040040041204140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282008222200200002002000200a1000a00000028004280200020020000200222208020a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005042104400004100c401004000140001401004014000140001004011804100001104210500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002085208888048201808280a09008808288008008a08088048280a080c0209008888250820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a411100000480110100480041000114008014400041000900404400900000444128400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021482222002080220000200002200002802200a000022000020000220082002222094200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042904444024100004100104010000905100004504800040104004100004120111104a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005208888008001888280809008c0808220080220808188048080a088c00080088882500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a411110080401000101400040010000408081000040010001404000401008044441280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001482222012090222080092002202002082002082002022002480082220482402222094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090444400010044014000000020010100400100404002000000014011004000111104800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002088880080008880808480208082800088088000a0808200908080888000800888820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111009048211040149205000250041108441005200050249401044209048044440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000222201200022202008000200202200020020002202002000080202220002402222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044440041204041004008106001050004001000504003040801004101024100111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888048241888280a0900880908a008008008028848088048280a088c120900888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011100104001005004100400004044000140001101000010041005004001040044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220020806220a021000a200022081202a0240822000228004202822300820022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000440241208041401240040041011000055000044041001001240141008241201100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008048240888080808000c09088008002a0008008848180008080808881209008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100904010004014020410000044100014000411000004102014010004010480400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120906220a028240a1020820022120824220020820428120a02822304824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024100c401405200042001411004010040100441400210002501401180412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048200888080a0802080808000c80080800980008080820082808088802090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000904831104004100510124104000004100000104124045004100104460904800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120902220202024020000228022020000202200a200002012020202220482400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041204441005040104009010020050000500200404801040105004111024100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241888280a48008c0928820884a8080a9088208a48188009280a088c120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004831105004000408101044000054001500001104040810001005044609000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906220a020200a20000200020228000a2020002000022802020282230480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c44140124814004105106021100804420304504100140924014111820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004188828080802880828200800880808088008020a0808a008080a088c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003110501480051802100401004410041100401004200c500094050446000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006220a02924022024820822022020020220220820920220124a02822300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c441405000104001450000211000000442000051400104000501411180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088280a0902880808200c800808080808009802080808a048280a088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105014920500104104100104021420104004104104005024940504400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a029200230242288120280202a0200a02408a2120620024a0282000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041405040104041010024014000140001401200404101040105014100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280a49008808288208048a09088848289008208a08088049280a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005014120408005044100044000410001100041105000810241405000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a028200a2020a200021220002222000224200022820228020a02800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000405248142049451044251040108401045211045149021409250100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a48028c0808a00c002809088888480a001802880818a0092800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149005100041440900140004001000140048114100045004940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029240a2024a288220208200263200208202208a2920228124a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005248146001411000050000400001000050000441400314092500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000249028c090882088428080a088828080a108820884818a049200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092051012414418091412050080502414480c1141240450248000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001240a3020228022028800224221220008a02200a202062812400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048144041011044014008104001040801401104404101140900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001028809288208808a09088808088848288088208a4808a0400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002051812504401084410140180c014041108401105240c502000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3020a200320220000a22002228000220260022820628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146049451040051040048041009001045001045149031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c0828a00880a808080888088808080a8088028a0818a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011810514409015402143000800614201540481145040c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003024a2882212a8240a4320826128120aa42208a2920600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000604945102001500044040140101100054002045149030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040928a20c808a080a08480809082808288098228a481000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125144100944100510904104845004114804114524000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a2882202a024220201224020221202a02208a29200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004945106421504010c40100401184010542130451490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128a20c848a08089808688b080c8808289098228a4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025144110044001401109004844014001100441145200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a288320220202a2300022000622a0202202608a280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000045104425104854024104904120150904521104510000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a20884a8080a988828080a088ca8080a9088228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144190154000510001036040004500015404c1140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000883212a824222221824920c22222120aa4260880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106405500050460344081160310500055013040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c80aa090a8888080948080888a8482a8098200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019095412052110411494410442502415484c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003212a82022222022080822022222020aa42600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006425504010404300c00180610104010552130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000484aa090898c8289a082c8a098c88482a90900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001095412140100500614300500401424154840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a8202a6220a22508522282232a020aa400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025504854824144124124114120950905520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa080a888848980a280c890888a8082a900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015410151080411404101441008454041540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8242a6320a22c20821a2282632a120a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000504854c403405211c425016011950905000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002090a8888088a081c0828880888a848200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012153190c124144914124184c654240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242a2321222028220a022242622a1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004854444100585100450d0041111509000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a98c8289a4a388e292c8a098ca8400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002153110d00404580d1010058446542000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6221a26420a222821322c2232a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054c6414492514411452491413195000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000298c868890a08888828488b098ca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013190511684611c4310b44504c6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006320a26920b22a26824b22826300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c64344d0114055014405916131800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8688b08188aa88c08688b09800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190d136944905504914b64584c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000121a229286232a6230a4a22c2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043445851a0514502c50d116100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689a4a2c8a88a89a292c8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d13414500d415805141645800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26c28e222a2a2238a1b22c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044da51e431494613c52d9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b4a2c8c8888989a296c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001369471144141144714b6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d28b22a26b22a268a5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da51447501405711452d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000034a388ea988cab88e296000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002947915524925544f14a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128f23aa22222ae278a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051e4554522515513c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023c8aa9ac9acaa89e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000791d535085655c4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f23aa2a362a2ae27800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4754d649359571380000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048ea8ac889a8ab8900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d515194c5455c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa6b36b66b2ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000754d44d5915957000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006a9a8caa98acab000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001535935d64d654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6b22bea26b280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004d6655d5335900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001acdaebad9ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000359b57756cd600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b36aaaab6680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066d75d75b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004dafaafad90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5f557d6c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016beebbeb40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7dd5df5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fbaaefa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f75d77c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001eebebbc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dd7f5d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003affae000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035ffd600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bffe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v07 : List (List ℕ) := [p10,p12,p14,p16,p18,p20,p22,p24,p26,p28,p30,p32,p34,p36,p38,p40,p42,p44,p46,p48,p50,p52,p54,p56,p58,p60,p62,p64,p66,p68,p70,p72,p74,p76,p78,p80,p82,p84,p86,p88,p90,p92,p94,p96,p98,p100,p102,p104,p106,p108,p110,p112,p114,p116,p118,p120,p122,p124,p126,p128,p130,p132,p134,p136,p138,p140,p142,p144,p146,p148,p150,p152,p154,p156,p158,p160,p162,p164,p166,p168,p170,p172,p174,p176,p178,p180,p182,p184,p186,p188,p190,p192,p194,p196,p198,p200,p202,p204,p206,p208,p210,p212,p214,p216,p218,p220,p222,p224,p226,p228,p230,p232,p234,p236,p238,p240,p242,p244,p246,p248,p250,p252,p254,p256,p258,p260,p262,p264,p266,p268,p270,p272,p274,p276,p278,p280,p282,p284,p286,p288,p290,p292,p294,p296,p298,p300,p302,p304,p306,p308]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas07 : AtlasOK 3113510400 310 0 b07 :=
  mkAtlas v07 (by decide +kernel) (by decide) (by decide)
def b13 : Atlas := ⟨3,0x404801002000040000120040000000000404000002020000000000200480000200004008012020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080900800120800004024100020000900000100000800000900004000824020000104800100901000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120041080000100800000101000800008000000000100001000808000001008000010820048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024000214802000020006000002100001004800012008000084000006000400004012840002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004804002904000024020800000120000204040002020400004800000104024000020940020120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900a0850000800000408802000010004000000000002000800004011020000010000a1050090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000201400a0110000804010001010820400000100080000020410808000802010000880500280400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028014820020100904220000824020004808010120004024100004420900804004128014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005042900440024020840000020000200840000021004000040000021040240022009420a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a085000800040000008000001000801000204000801000800000100000020001000a10500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001410a4101100800820104010900000020100000804000000908020804100100880825082800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028214020200000806000200804000000008000100000000201004000601000004040284140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001042800404020020400100000010200000006000000040800000080020400402020014208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008520880804804108028004100840900020004000902100820014010820120101104a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a4001000800801001000900008000000090000000100009000800801001000800250800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214802200000104020002000082000000000000000004100004000402080000044012840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002904004024120c0400012080420010000402000080042010480002030482402002094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052080880000010000008010000010800000000010800000801000000800000110104a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024110000900821004014800018020000090900000401800012802008410090000882400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000822020120904000a009240800240200100080040240010249005000209048040441000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001044400200200040400000042000010020004008000042000000202000400400222080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008880040201800000009000001000004000200000800000900000001804020011100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001111009048200000009200101040040009000200208080049000000041209008888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000222201200042008021000010042000001080000042008000084010042000480444400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004440200204000405000102000000020204040000000408000a02000204004022200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888048241008000241008001208008040201001048001008240001008241201110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011008048110000008204081010400000000000208081020410000008812010088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002201001060000000200a20000000020000040000000045004000000060800804400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040241208441004248042008041020200040408201004201242008221048240200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008048041080080201000c0120200400000002004048030008040100108201201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900830100000800010001000080000000100008000800010000080c100900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001209060208001040000240008200200040041000240000208001040609048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241208400400240102000040020210008404002000040802400200210482400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048241880200841028409002000840801021000400902140821004011824120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001048201050048201001240001808040201018000248008041200a0804120800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020904220200004003000200800000000000001004000c00200004044209040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120c00000420800600100002420000000424000080060010420000030480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024180820024902000128800000800900100000114800040924004101824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004831005010800108021040100840000021008020840108001080a008c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106200202804000020020010002000004000800400400002014040046080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c441001248006048051024241000008242408a0120600124800822300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000188808000100040100200000200108004000004008020008000101118000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031100010900408004004080010020400800102002001020090800088c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002220802924021004a00820100824024100804100520084024940104440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044140120000204040002024000000000240400020204000048028220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008828084102080100800c802001000800401300100801040821014110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001050049201080201401008101000008081008028040108049200a0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020a001240810048080020008042042010004001012008102480050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001404208146008401024200000108000004240802100628104202800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280a4900800900020404800100900800120204000900100925014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005014820018000100000040101000808020000008000180041280a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000202904082004008030022000086100004400c010020041020940400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005248142049000060251008040201008a4060000920428124a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49008401080200842801001080080142100401080210092500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149204181000000900140010108080028009000000818204928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029240230248200001008240840210241008000041240c40249400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001248002000410060200000040602000000406008200040012480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049020c012000040080090000000009001002000048030409200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012050812510409094012003090c0048029090208a4810a048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000240a102420801000a0002040002040005000801042408502400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008146008040020205000100402008000a04040020100628100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c0920a20804020108904020910804020104504903140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000518025040080900021400909002840009010020a4018a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a30042008121080200a600000650040108481004200c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146049041060204048048200041201202040608209206280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c0908a00000020100088060110008040000005109031000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018120040190800000010809010800000010980200481800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003024820820120004204320004c204200048041041240c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049411024210040508402040210a020084240882920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092800048008010280080001001408010012000149000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012510418090402012090c0309048040209018208a4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a280300080040061012048086002001000c014524000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000094500242440084040010008002021002242400a290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a20c84a2090210c0289140308409045213045140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051440808500001018090009018080000a1010228a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000228812102804004021026408402002014084811440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005106024104800c240049200243001208240608a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a20c04a0010810004009002000810800520304500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004419085010042180c016803018420080a10982200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832122824024100a0492050082402414484c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106421100040024240801024240020008842608000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c840801021840008108100021840801021300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001909041211208081229448101048848209098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321280242842018061086018042142401484c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004254008144202405801a024042281002a420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000084aa090090484013402c8021209009055210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009540210118081008010081018808402a900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a804286000004420422000006142015480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005504814864300c250a4300c26128120aa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa09089080481302040c8120109109055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054120430908022806014401090c20482a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002824026120824500f00a241048640241400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001048408602400a406025002406102120800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a18c02019421084298040318509000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012152090d1248009001248b0904a848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242a4321204400c0300220484c254240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000854c202044a00e0700522040432a1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98486093481402812c90612195000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000153180d010842909421080b018ca8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6301206c005000a00360480c6540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014c64304924120604824920c2632800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000098c848910218060184089121319000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031908032902809014094c01098c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002321826d28d21084b14b64184c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000643409a106020406085902c26000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c868194030080100c0298161300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d12690590c0309a09648b0800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000021a2452860120480614a245840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344ca10a46108625085322c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689b483482090412c12d916000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005136847819000981e216c8a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000226d007028861140e00b6440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004da41a4344922c25825b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b4a1c84a1085213852d90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000369428185108a1814296c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d28d238249241c4b14b400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a51e034046202c078a58000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a3c0ca1a0585303c5200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014790c5259a4a309e2800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028f2122420424484f1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011e4610c2643086278800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c8e09a492590713c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000791d025891a40b89e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000323a863168c615c4c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000475492696492ae200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008ea90cd0b30957100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5308b0d10cab800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003aa693696c9655c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000154d6296946b2a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a9ac58f1a35950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005359a4f259aca00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026b3436c2cd640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d66c39c366b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000acda59a5b350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000059b5a65ad9a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000336bc63d6cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d7c93eb60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dafb0df5b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035f70efac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bee977d4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017dd6bbe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbaf5df000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000775faee0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ebfd740000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d7feb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afff5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005fffa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003fffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v13 : List (List ℕ) := [p15,p17,p19,p21,p23,p25,p27,p29,p31,p33,p35,p37,p39,p41,p43,p45,p47,p49,p51,p53,p55,p57,p59,p61,p63,p65,p67,p69,p71,p73,p75,p77,p79,p81,p83,p85,p87,p89,p91,p93,p95,p97,p99,p101,p103,p105,p107,p109,p111,p113,p115,p117,p119,p121,p123,p125,p127,p129,p131,p133,p135,p137,p139,p141,p143,p145,p147,p149,p151,p153,p155,p157,p159,p161,p163,p165,p167,p169,p171,p173,p175,p177,p179,p181,p183,p185,p187,p189,p191,p193,p195,p197,p199,p201,p203,p205,p207,p209,p211,p213,p215,p217,p219,p221,p223,p225,p227,p229,p231,p233,p235,p237,p239,p241,p243,p245,p247,p249,p251,p253,p255,p257,p259,p261,p263,p265,p267,p269,p271,p273,p275,p277,p279,p281,p283,p285,p287,p289,p291,p293,p295,p297,p299,p301,p303,p305,p307,p309,p311]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas13 : AtlasOK 3113510400 310 1 b13 :=
  mkAtlas v13 (by decide +kernel) (by decide) (by decide)
def b14 : Atlas := ⟨4,0x404805042100440004000040100500014200045100021400050040100001000110042105009010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900a085008888040040880080a00028809002004808a0002808008810010088880508280480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120141024101100904820104004020110004104100044020100104020904804404120414024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024028200022220020802220202020002000208820002000202020222008200222200020a01200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004805042100404000000c00000104010400100000400104010400000180000010100421050090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100a0852088880082010882008480080090882088480080090802088402080088882508280400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002014102400100080400100500400000010004010004000000100500400100800400120414020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002821082222002010202020202000202002000200202000202020202040200222208420a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005040904004004120404100120810004101104404100040824004101024100100104810500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a08020888800800008008000802840028000000a0010a008000800800008008888200828000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141084110000104031004010000500005004010050000500004010046010400004410841400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008214822220120806020a02824022020a20020022820220120a0282030082402222094208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004290444000012004404012001040004500200510001040024010110024000011104a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008520888800820088000080000880000a008802800008800008000088020800888825080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a4111100904000104004100400024144000114120001004100104000104804444128400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014822220020006220a020240230202088020088202062012020282230002002222094000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029044440201004000405000100040001020204000100040005010001004020111104a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000520888804824088820024800880800820800820800808800920020888120900888825000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024111100004011005000000008004040100040101000800000005004401000044441200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000822220020002220202120082020a0002202200028202080242020222000200222208000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444402412084410052481400094010442110401480014092500411082412011110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088880480008880802000080080880008008000880800800020080888000900888800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011110010481010401002041800414001000400141000c102004010404090400444400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002220120906220a028240220242280200200200a2120220120a02822304824022200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444004100040140104010000101100005000044040000401040140100041001110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008800820188828084002880008820480a809020880008a001080a088c0208008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110090482010500490010010404400015400011010400400490050402090480440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002012090222020202000302422002000a8002002212060002020202220482402000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040241004001005008104000011040005000104400001040805004001004120100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048241888280a0902840820800884820908800820810a048280a088c1209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009040310050148001080050440100401004011050008400094050046010480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001208022202028200820202000320020200260002020208020a0202220082400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024120c44100104014404904100000104000004104901140104004111824120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004824088808080900800008a00880800008088028800008048080808881209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104811104014100410024040080140001400801012004100414010444090400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906220a02920023024a2082212a0202a4220822920620024a02822304800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120c441401000102040411000015000540000441010204000401411182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241888280808028800008000808a00028808000800008a008080a088c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083110500492050010414418084402011080c114104005024900504460800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000106220a020200a2020a08020022020202200200828202280202028223040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c441405200146008401004011040104401004010803140025014111800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001888280a49008809208208808808008088088208248088049280a088c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000031105014000410005140000844000001108000145000410001405044600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a028240a20202080320020202020200260082020228120a02822000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000441405248140041041040041008508041001041041001409250141100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008280a48008c0908a20480a0080a808028090228848188009280a08000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105014100410104040090050000500005004801010404100414050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a02924022020a20820122824222120a24020822820220124a028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001405048102001411040011000104000440010441400204090501400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280a080288082880008488000888800089080008a0808a008280a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010149205081251441109441004210041148441145240850249404000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029200a302022803000a024222221202800600a2020628024a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005240144001051024005000100040005001204504001140125000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a4902880928a2088082080098c8008208088228a4808a04928000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014920518005044000140001000004000140001105000c502494000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009240a302422082210a020282220a020284220822120628124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248144049051060245048140201409051203045049011409200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049028c0808a00880a2000890884880022808802880818a0490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001205101040441100500204100041020050044110104045024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a2024a20822022824222020222120a202208229202281000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008146049411004211040500603005010442100441490314080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c0828800c808800028880088a000088098008a0818a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005181251441001441001201040240041140041145240c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3020a2802202a020202220222020202a02200a28206280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004604145102405500850c002001850805501204514103100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0928a20884aa090290c820984a0482a9088228a4818000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018125144080054001101005004044001500081145240c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001024a28832022820282120202420a020a202608a292040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004945104025104014424104121140104520104514900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928a20880a809088080489008088480a8088228a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125144190854100431004010046100415084c11452400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a28832122820226021a22c20322020a242608a2900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000945104401100050044240121100500044011045148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a20c8088080a88c0008800188a808088098228a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000114411094412150090412410480542411484411440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002882212a0202a6220a020282232a0202a42208a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005106405500014400040d81000114000550130450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220c84aa090888886092483088888482a90982200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419015400141180d10204580c4140015404c100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000083202a8242a2220202520202222a120aa026080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006425504814844104525104110940905521300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c84aa08088888088202088088888082a909800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019095410041010c030006018404100415484c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001212a824226320a26820b22826322120aa42400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004255048500401401850c0140100509055210000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa080a98882889421488a088ca8082a9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095412152090510490490450482542415480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a8202a2221226028a032242222a020aa400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055040544201045010405104021150105500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a090a98c8288b08208688a098ca8482a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001412153100d0148471094058046542414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008242a22202228207020a2202222a12080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004854c6430490512450490613195090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a88c848880a0882808890988a8480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001215111040161440114340104445424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a6320a26928e238a4b2282632a100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000854c4434010116034404016111950800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98886899082888a084c8b088ca8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001531905124945104514924504c654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6321a22428222220a1222c263280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c641445a1184710c42d1141319000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c8289a482c8a89a092c8a098c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003190d13404501540510164584c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321a22c20622aa23021a22c2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064344da512415412452d9161300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048688a4a188ca988c29288b0900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d1161468145140b1434458400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26928b22a22a268a4b22c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344d051403505601450591600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000689b0a3888a8a888e286c8b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000113694790c525184f14b64400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d28b23222226268a5b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004da51c4510504511c52d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4a2c8a89ac8a89a296c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003694511d405015c4514b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d28e23aa6232ae238a5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a51e455492495513c528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a3c8ea88888ab89e290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001479155148945544f1400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f22aa6b26b2aa278800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4754d421595713c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c8ea8a8d8a8ab89e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000391d535924d655c4e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000123aa2b2226a2ae2400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047545465315157100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea9acdad9acab800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d535135645655c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001aa6a32aa62b2ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054d64d759359500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029ac8afa89aca000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000135995754cd6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b36baeb66b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d66d5dd5b35800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cdaaaaad9a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b5d75d6cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000136beabeb640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d7d55f5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005afbaefad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000035f7577d600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000beeabbe8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dd75df0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007bafaef000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000375fd760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebfeb80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7ff5800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fffa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v14 : List (List ℕ) := [p14,p16,p18,p20,p22,p24,p26,p28,p30,p32,p34,p36,p38,p40,p42,p44,p46,p48,p50,p52,p54,p56,p58,p60,p62,p64,p66,p68,p70,p72,p74,p76,p78,p80,p82,p84,p86,p88,p90,p92,p94,p96,p98,p100,p102,p104,p106,p108,p110,p112,p114,p116,p118,p120,p122,p124,p126,p128,p130,p132,p134,p136,p138,p140,p142,p144,p146,p148,p150,p152,p154,p156,p158,p160,p162,p164,p166,p168,p170,p172,p174,p176,p178,p180,p182,p184,p186,p188,p190,p192,p194,p196,p198,p200,p202,p204,p206,p208,p210,p212,p214,p216,p218,p220,p222,p224,p226,p228,p230,p232,p234,p236,p238,p240,p242,p244,p246,p248,p250,p252,p254,p256,p258,p260,p262,p264,p266,p268,p270,p272,p274,p276,p278,p280,p282,p284,p286,p288,p290,p292,p294,p296,p298,p300,p302,p304,p306,p308,p310]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas14 : AtlasOK 3113510400 310 1 b14 :=
  mkAtlas v14 (by decide +kernel) (by decide) (by decide)
def b15 : Atlas := ⟨5,0x4048040009040000201208001000048000008000040000048000200041201000008240008048080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009002084000008040000008080040000400000000008000080040400000080400000841002400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001200010a4010000100030000010800008024000090040000420000030002000020094200012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024020014820000120104000000900001020200010102000024000000820120000104a00100900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004805042800040000020440100000800200000000000100040000200881000000800050828048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100a005008800040200800080841020000008004000001020840400040100800044028014020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001400a41001008048211000041201000240400809000201208000221048040200209400a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002821480220012010420000010000100420000010802000020000010820120011004a105000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005042800400020000004000000800400800102000400800400000080000010000800508280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a085208088040041008200848000001008000040200000048401040208008044041284140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001410a0101000004030001004020000000040000800000001008020003008000020201420a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000082140020201001020008000000810000000300000002040000004001020020101000a10400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429044040240208401400208042048001000200048108041000a00841009008088250800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085200080040040080080048000400000004800000008000480040040080080040012840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a4011000000820100010000410000000000000000020800020002010400000220094200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014820020120906020000904021000800020100004002100824000101824120100104a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029040440000008000004008000008400000000008400000400800000400000088082500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001208800048041080200a40000c010000048480000200c000094010042080480004412000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004110100904820005004920400120100080040020120008124802800104824020220800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000822200100100020200000021000008010002004000021000000101000200200111040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004440020100c00000004800000800002000100000400000480000000c02010008880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888804824100000004900080820020004800100104040024800000020904804444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000111100900021004010800008021000000840000021004000042008021000240222200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002220100102000202800081000000010102020000000204000501000102002011100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000444024120804000120804000904004020100800824000804120000804120900888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008804024088000004102040808200000000000104040810208000004409008044000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001100800830000000100510000000010000020000000022802000000030400402200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020120904220802124021004020810100020204100802100921004110824120100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004024020840040100800600901002000000010020240180040200800841009008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004804180800004000080008000400000000800040004000080000406080480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000904830104000820000120004100100020020800120000104000820304824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120904200200120081000020010108004202001000020401200100108241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024120c401004208142048010004204008108002004810a0410802008c12090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000824100828024100800920000c0402010080c000124004020900504020904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000104821101000020018001004000000000000008020006001000020221048200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906000002104003000800012100000002120000400300082100000182400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120c041001248100009440000040048008000008a400020492002080c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241880280840008401082008042000001080401042008400084050046090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008310010140200001001000800100000200040020020000100a0200230400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006220800924003024028812120800004121204500903000924004111800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c440400008002008010000010008400200000200401000400008088c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000188800084802040020020400080102004000810010008100484000446000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011104014920108025004100804120120804020802900420124a00822200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a0090000102020001012000000000120200010102000024014110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004414042081040080400640100080040020098008040082041080a088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000828024900840100a00804080800004040804014020084024900504000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000105000920408024040010004021021008002000809004081240028200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a021040a30042008121000000840000021204010803140821014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001405248040048001020240008048040009010200048008049280a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000280a41000c0000800000200808004040100000040000c002094050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010148204100200401801100004308000220060080100208104a02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029240a10248000301288040201008045203000049021409250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005248042008401004214008008400400a10802008401080492800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49020c08000004800a000808404001400480000040c102494000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014920118124100000804120420108120804000020920620124a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000924001000208030100000020301000000203004100020009240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024810600900002004004800000000480080100002401820490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000902840928820484a009001848600240148481045240850240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001205081210400800500010200010200028004008212042812000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a3004020010102800080201004000502020010080314080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014604905104020100844820104884020100822824818a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c012820040480010a004848014200048080105200c500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005180210040908401005300000328020084240802100628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a30248208301020240241000209009010203041049031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046048450000001008004403008800402000000288481880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0900200c84000000084048084000000084c0100240c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018124104100900021021900026102100024020820920600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a088121080202842010201085010042120441490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049400024004008140040000800a040080090000a480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928820c0482010090486018482402010480c104524000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125140180040020030809024043001000800600a29200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a280121220042020008004001010801121200514800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001451064251048108601448a01842048229098228a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028a2040428000080c04800480c0400005080811450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011440908140200201081320420100100a042408a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028830120824006120024900121800904120304500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005106025000840800200480100040840029018228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220c8428080210c0600b40180c2100405084c11000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190914120120805024902804120120a24260800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000832108800200121204008121200100044213040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006420400810c20004084080010c20400810980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c84820908904040914a2408082442410484c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019094012142100c03084300c0210a1200a4260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212a0040a2101202c00d012021140801521000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004255048048242009a016401090480482a908000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa010808c04080400804080c404201548000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000954021430000022102110000030a100aa40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8240a43218061285218061309409055000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055048448402409810206409008488482a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a09021848401140300a2008486102415000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014120130904122807805120824320120a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000824204301200520301280120308109040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004850c60100ca1084214c02018c2848000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a9048689240048009245848254240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001215219090220060180110242612a12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a6101022500703802910202195080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054c243049a40a014096483090ca8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98c06808421484a10840580c6540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015318090360028005001b0240632a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a6321824920903024124906131940000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c642448810c0300c204489098c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c8401948140480a04a60084c600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001190c1369469084258a5b20c26200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321a04d083010203042c8161300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064340ca0180400806014c0b09800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000086893482c860184d04b2458400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d122943009024030a5122c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26508523084312842991600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344da41a410482096096c8b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000289b423c0c8004c0f10b6450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011368038144308a07005b2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d20d21a2491612c12d900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004da50e4250842909c296c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4a140c288450c0a14b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001694691c124920e258a5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d28f01a023101603c52c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000251e0650d02c2981e290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c86292cd25184f14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000147909121021224278a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008f23086132184313c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4704d2492c8389e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003c8e812c48d205c4f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000191d4318b4630ae2600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023aa4934b2495710000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000475486685984ab880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea98458688655c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001d5349b4b64b2ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aa6b14b4a359540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054d62c78d1aca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029acd2792cd650000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001359a1b6166b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b361ce1b3580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000566d2cd2d9a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cdad32d6cd0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b5e31eb6600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036be49f5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d7d86fad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afb877d6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015f74bbea00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000beeb5df4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007dd7aef8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003bafd77000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000175feba0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebff5c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000057ffa800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v15 : List (List ℕ) := [p13,p15,p17,p19,p21,p23,p25,p27,p29,p31,p33,p35,p37,p39,p41,p43,p45,p47,p49,p51,p53,p55,p57,p59,p61,p63,p65,p67,p69,p71,p73,p75,p77,p79,p81,p83,p85,p87,p89,p91,p93,p95,p97,p99,p101,p103,p105,p107,p109,p111,p113,p115,p117,p119,p121,p123,p125,p127,p129,p131,p133,p135,p137,p139,p141,p143,p145,p147,p149,p151,p153,p155,p157,p159,p161,p163,p165,p167,p169,p171,p173,p175,p177,p179,p181,p183,p185,p187,p189,p191,p193,p195,p197,p199,p201,p203,p205,p207,p209,p211,p213,p215,p217,p219,p221,p223,p225,p227,p229,p231,p233,p235,p237,p239,p241,p243,p245,p247,p249,p251,p253,p255,p257,p259,p261,p263,p265,p267,p269,p271,p273,p275,p277,p279,p281,p283,p285,p287,p289,p291,p293,p295,p297,p299,p301,p303,p305,p307,p309]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas15 : AtlasOK 3113510400 310 1 b15 :=
  mkAtlas v15 (by decide +kernel) (by decide) (by decide)
def b16 : Atlas := ⟨6,0x4805042804444020020440040500014404801002404500014040044080080444402841402400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900a081208088048241008200201008800208208002201008008201048240220209020a0120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120141000111100104011101010100010001044100010001010101110041001111000105009000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024028210802020000006000000820082000800002000820082000000c00000080802108280480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000805042904444004100844100424004004844104424004004840104420104004444128414020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100a08120008004020008028020000000800200800200000008028020008040020009020a01000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141084111100100810101010100010100100010010100010101010102010011110421050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028204820020020902020800904080020808822020800204120020808120800800824082800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005040104444004000040040004014200140000005000850040004004000040044441004140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0842088000082018802008000280002802008028000280002008023008200002208420a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410a4111100904030105014120110105100100114101100905014101804120111104a10400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214822200000900220200900082000228010028800082001200808801200000888250800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042904444004100440000400004400005004401400004400004000044010400444412840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008520888804820000820020802000120a200008a09000080208008200008240222209420000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a411110010003110501012011810104401004410103100901014111800100111104a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148222201008020002028000800200008101020000800200028080008020100888825000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029044440241204441001240044040041040041040040440049001044409048044441280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001208888000200880280000000400202008002008080040000000280220080002222090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041111001000111010109004101050001101100014101040121010111000100111104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000222201209042208029240a0004a008221088200a4000a049280208841209008888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044440240004440401000040040440004004000440400400010040444000480444400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008888008240808200801020c0020a0008002000a080060810020082020482002222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011100904831105014120110121140100100100510901100905014111824120111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002220020800200a00820080000808800028000220200002008200a00800208008880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044004100c44140420014400044102405404810440004500084050446010400440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008804824100828024800800820220000aa0000880820020024802820104824022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100904811101010100018121100100054001001109030001010101110241201000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020120802000802804082000008820002800082200000820402802000802090080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024120c441405048142041040044241048440041040850241405044609048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048201880280a400084002822008020080200882800420004a0280230082400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009040111010141004101010001900101001300010101040105010111004120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001209062208008200a2024820800000820000020824808a0082002088c1209000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000241204440404048040000450044040000404401440000402404040444090480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008240888200a0802080120200400a0000a0040080900208020a0082220482000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004831105014900118125104110950101521104114903100125014111824000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906220a0080008102020880000a8002a0000220808102000200a088c1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120c44140404014400004000404500014404000400004500404050446090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004188828024902800820a20c042201008840608a0820028124802822304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000831105010100510105040100110101011001004141011401010141118200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006220a029000a30042008020088200822008020084018a001280a088c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c441405248044049041044044040040440441041240440249405044600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001888280a0002080028a00004220000008840000a2800208000a028223000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105014120510101040190010101010100130041010114090501411000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a029240a0020820820020804284020800820820800a049280a0880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004140524004604845102405004054040140481144240c400494050400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008280a08020808202004802800028000280240080820208020a0282000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005014920110105104100914121110905120104114101100925014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a02824081000a08820008800082000220008220a00102048280a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001405040144041440004244000444400044840004504045004140500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080a4902840928a20884a208021080208a42208a2920428124a020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000149005181011401800501211111090140030051010314012500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000029200a20008288120028000800200028009022820008a0092800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000524814404945104404104004c640041040441145240450249400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49028c0028220000a00008000020000a0000882800628124a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000049205181211041108501014111050101421104110903140924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001240a20248288301228240a0100a04828901822824808a04900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024814604045004405100044844244001140440144040c502480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009028808202208802801020800208100280220880820228120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000205101251041101141211101011109051011041149011408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040a3024a08802108820280301802808221080220a4818a040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014604144006404400014440044500004404c0045040c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c0928a20800a208009008201200208a00208a2920628000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000518105140110150101011101110101015011005141031400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023020a2881202a804286001000c28402a8090228a081880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000604945104425504814864104c250241548441145240c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c0928a204002a000880802802022000a800408a29206000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008125144190114101410901012105010510130451490200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a288201288200a2120820908a008229008228a4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004945104405404844040244804044240540441145240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928a20c842a08021880200802308020a842608a29200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002514419091410113010d116101910105121304514800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a28822008800280221200908802800220088228a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001451064044040544600044000c4540404404c11450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a20884a2090a80482092082402a1208a42208a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014411095010153110501014111950101521104500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002883202a8000a2000206c080008a0002a8098228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000110642550484444430492418444442415484c110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c80aa000a08c06881022c0620a000aa0260800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000419015412151110101290101111509055013040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003212a8240a4220822928820884a0482a9098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064255040444440441010440444440415484c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c84aa08020808601800300c20208020aa42600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009095412113190513410591413191090552120000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212a824280200a00c28600a008028482a9080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025504054c441444a10a4450446540415480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa090a90482882482482282412a120aa400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095410151110913014501912111150105520000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a8202a21008228082028820108a8082a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001504854c64144584104344504c654241500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a090a9880680a423884a02c0232a120a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041215111011141038105110111150904000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242a632182482892282483098ca8480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000485446424440504414044484c45424000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a8888200b0a2008a1a0082222a1200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002153190513494711c5259141319508000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000042a6221a00808b01a20200b088ca840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054c44344c8414445042645844654000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98c828924a288228a492282632a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053190d112141111105091161319400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026320a22d08c2388621688a098c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c64144d24164544d04964504c6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018c8689a02280aa02880b22c26300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190d116103115511810d11613000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321a26d28920aa092296c8b09800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000243445250c4654c461494458480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008688b0a340a28a058a1a22c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d134945915115134525916000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26828a01a82b00a282c8b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000344d851c44545444714364580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089b4a3c862928c278a5b220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001369459191111313452d9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d28e2288282288e296c80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da5164544d64544d14b600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b4a288ea0280ae228a5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000694711d531195711c52c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000528f22aa4924aa89e29400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000251e4754444455c4f148000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c8aa8a44a2aa278a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004791553593595513c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f23aa6a10acab89e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e4754546c5455c4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c8ea9ac926b2ae2700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000091d515911351571200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023aa2a3298a8ab880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000754d66d6cd655c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea9a89ab22b2ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d5351955315956000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6b26bac9aca80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d6457d44d6500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009accabaa66b20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000359b5d75b35800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006b36aeead9ac0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000166d55556cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdaebaeb660000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b5f55f5b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036beaafad80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d7dd77d680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001afbabbeb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f755df4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eebaef8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003dd7d778000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bafebb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075ff5c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006bffac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017ffd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffe000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v16 : List (List ℕ) := [p12,p14,p16,p18,p20,p22,p24,p26,p28,p30,p32,p34,p36,p38,p40,p42,p44,p46,p48,p50,p52,p54,p56,p58,p60,p62,p64,p66,p68,p70,p72,p74,p76,p78,p80,p82,p84,p86,p88,p90,p92,p94,p96,p98,p100,p102,p104,p106,p108,p110,p112,p114,p116,p118,p120,p122,p124,p126,p128,p130,p132,p134,p136,p138,p140,p142,p144,p146,p148,p150,p152,p154,p156,p158,p160,p162,p164,p166,p168,p170,p172,p174,p176,p178,p180,p182,p184,p186,p188,p190,p192,p194,p196,p198,p200,p202,p204,p206,p208,p210,p212,p214,p216,p218,p220,p222,p224,p226,p228,p230,p232,p234,p236,p238,p240,p242,p244,p246,p248,p250,p252,p254,p256,p258,p260,p262,p264,p266,p268,p270,p272,p274,p276,p278,p280,p282,p284,p286,p288,p290,p292,p294,p296,p298,p300,p302,p304,p306,p308]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas16 : AtlasOK 3113510400 310 1 b16 :=
  mkAtlas v16 (by decide +kernel) (by decide) (by decide)
def b17 : Atlas := ⟨7,0x48010420000040200000040400200002000000000040000400202000000402000004208012000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009000085200800008001800000840000401200004802000021000001800100001004a10000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001201000a410000090082000000480000810100008081000012000000410090000082500080480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002402821400020000010220080000400100000000000080020000100440800000400028414024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080500280440002010040004042081000000400200000081042020002008040002201400a010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a00520800804024108800020900800120200404800100904000110824020100104a005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001410a40110009008210000008000080210000008401000010000008410090008802508280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000282140020001000000200000040020040008100020040020000004000000800040028414000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050429040440200208041004240000008040000201000000242008201040040220209420a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0850080800002018000802010000000020000400000000804010001804000010100a1050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000410a0010100800810004000000408000000180000001020000002000810010080800508200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000214822020120104200a001040210240008001000240840208005004208048040441284000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000429000400200200400400240002000000024000000040002400200200400400200094200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000085200880000041008000800020800000000000000001040001000100820000011004a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a410010090483010000482010800400010080002001080412000080c1209008008250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000148202200000040000020040000042000000000042000002004000002000000440412800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009044000240208401005200006008000024240000100600004a0080210402400022090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020880804824100028024902000900800400200100900040924014000824120101104000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004111000800800101000000108000040080010020000108000000808001001000888200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022200100806000000024000004000010000800002000002400000006010080044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004444024120800000024800404100100024000800820200124000000104824022220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888804800108020084000040108000004200000108020000210040108001201111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011100800810001014000408000000080810100000001020002808000810010088800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002220120904020000904020004820020100804004120004020900004020904804440000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000044020120440000020810204041000000000000820204081040000022048040220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008804004180000000802880000000080000100000000114010000000182002011000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100904821104010920108020104080800101020804010804908020884120900800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020120104200200804003004808010000000080101200c00201004004208048040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024020c040000200004000400020000000040002000200004000020304024000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000048241808200041000009000208008001001040009000008200041018241200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009048210010009004080001000808400210100080001020090008008412090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001209062008021040a10240080021020040840010024085020840100460904800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041208041401208040049000060201008040600009200201048028201048200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008241088080001000c0008020000000000000040100030008000101108241000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004830000010820018004000090800000010900002001800410800000c12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000906020800924080004a20000020024004000004520001024900104060900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120c401404200042008410040210000008402008210042000420280230480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041880080a010000080080040008000010002001001000008050100118200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003110400492001812014409090400002090902280481800492002088c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006220200004001004008000008004200100000100200800200004044600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c440004240102001001020004008100200040800800408024200022300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000888200a4900840128020804020900904020104014802100925004111000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001105004800008101000080900000000009010000808100001200a08800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000220a02104082004020032008004002001004c004020041020840504400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041401248042008050040204040000202040200a01004201248028200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008280049020401202000800201081080400100040480204092001410000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000050108205180210040908000004200000109020084018a041080a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a0292402002400081012000402402000480810002400402494050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014052080060000400000100404002020080000020000600104a0280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080a4102080100200c00880002184000110030040080104082501000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014920508124000180944020100804022901800024810a0492800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000292402100420080210a0040042002005084010042008402494000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005248106040000024005000404202000a00240000020608124a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a49008c092080000402090210084090402000010490310092500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000492000800104018080000010180800000101802080010004920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012408300480001002002400000000240040080001200c102480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004814204944102425004800c243001200a42408229204281200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009028409082004002800081000081000140020041090214090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000205180201000808140004010080200028101000804018a04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a30248288201008042241008244201008041141240c50000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000146009410020240008500242400a10002404008290062800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028c0108020484200802980000194010042120401080314000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000518124104180810120120800104804808101820824818a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023024228000000804002201804400201000000144240c400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006048010064200000004202404200000004260080120600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c092082080480010810c800130810800120104104903000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000125044090840101421008100842808021090220a48000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000024a000120020040a0020000400502004004800052400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004944106024100804824300c24120100824060822920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000928a00c0020010018404812021800800400300514900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002514009091002101000400200080840089090028a400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a28832128824084300a24500c2102411484c114500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000145102021400004060240024060200002840408a28000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008a204840a010010084099021008008050212045100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014418090412003090012480090c0048209018228000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000288301280042040010024008002042001480c11400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011064214040108603005a00c0610802028426088000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020c848a0900904028124814020900905121304000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004190844001000909020040909000800221098200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000032102004086100020420400086102004084c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064241048448202048a5120404122120824260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c84a0090a1080601842180601085090052130000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000109500205108090160068090108a0400a9080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000212a824024121004d00b2008482402415484000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002550084046020402004020406202100aa40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004aa010a18000011081088000018508055200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000015412052190c03094290c030984a0482a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a824224201204c08103204804244241540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001504810c242008a01805100424308120a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a090098482091403c0289041219009050000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000041210218090029018094009018408482000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000242863008065084210a60100c6142400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004854824344920024004922c2412a12000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090a90c8481100300c008812130950900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002153080811280381c014881010ca84000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6121824d20500a04b24184865400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000054c603404210a425084202c0632a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a98c0481b0014002800d8120319500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000053190c12490481812092483098ca0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002632122440860180610224484c640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c64200ca40a024050253004263000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008c8609b4a3484212c52d90613100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000190d026841808101821640b09800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000321a06500c020040300a60584c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000043449a4164300c26825922c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000868914a1804812018528916100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d132842918421894214c8b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a26d20d20824104b04b64580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144da11e064002607885b2280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000089b401c0a2184503802d9100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000013690690d1248b096096c800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000026d2872128421484e14b640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000da50a061442286050a5b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b4a348e092490712c52d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000694780d011880b01e29600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128f0328681614c0f14800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051e4314966928c278a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a3c8489081091213c5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000047918430990c2189e200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f238269249641c4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e474096246902e27800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c8ea18c5a318571300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011d5249a5924ab8800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023aa43342cc255c40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000754c22c34432ae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ea9a4da5b259570000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000055358a5a51acaa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a6b163c68d6540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014d6693c966b280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009acd0db0b3590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000359b0e70d9ac00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b3696696cd40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000166d6996b66800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cdaf18f5b30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b5f24fad800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036bec37d6c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7dc3beb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000afba5df5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f75aefa000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003eebd77c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001dd7ebb8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000baff5d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000075ffae00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002bffd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017ffe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003ffc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩
def v17 : List (List ℕ) := [p11,p13,p15,p17,p19,p21,p23,p25,p27,p29,p31,p33,p35,p37,p39,p41,p43,p45,p47,p49,p51,p53,p55,p57,p59,p61,p63,p65,p67,p69,p71,p73,p75,p77,p79,p81,p83,p85,p87,p89,p91,p93,p95,p97,p99,p101,p103,p105,p107,p109,p111,p113,p115,p117,p119,p121,p123,p125,p127,p129,p131,p133,p135,p137,p139,p141,p143,p145,p147,p149,p151,p153,p155,p157,p159,p161,p163,p165,p167,p169,p171,p173,p175,p177,p179,p181,p183,p185,p187,p189,p191,p193,p195,p197,p199,p201,p203,p205,p207,p209,p211,p213,p215,p217,p219,p221,p223,p225,p227,p229,p231,p233,p235,p237,p239,p241,p243,p245,p247,p249,p251,p253,p255,p257,p259,p261,p263,p265,p267,p269,p271,p273,p275,p277,p279,p281,p283,p285,p287,p289,p291,p293,p295,p297,p299,p301,p303,p305,p307]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem atlas17 : AtlasOK 3113510400 310 1 b17 :=
  mkAtlas v17 (by decide +kernel) (by decide) (by decide)
def row12_0 : List Row := [⟨b03,p10⟩,⟨b04,p11⟩,⟨b05,p12⟩,⟨b06,p13⟩,⟨b07,p14⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check12_0 : Done 3113510400 310 13 12 0 :=
  finish (rs:=row12_0) (by decide) (by decide) (consOK (r:=⟨b03,p10⟩) atlas03 o10 (consOK (r:=⟨b04,p11⟩) atlas04 o11 (consOK (r:=⟨b05,p12⟩) atlas05 o12 (consOK (r:=⟨b06,p13⟩) atlas06 o13 (consOK (r:=⟨b07,p14⟩) atlas07 o14 nilOK))))) (by decide +kernel)
def row12_1 : List Row := [⟨b13,p10⟩,⟨b14,p11⟩,⟨b15,p12⟩,⟨b16,p13⟩,⟨b17,p14⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check12_1 : Done 3113510400 310 13 12 1 :=
  finish (rs:=row12_1) (by decide) (by decide) (consOK (r:=⟨b13,p10⟩) atlas13 o10 (consOK (r:=⟨b14,p11⟩) atlas14 o11 (consOK (r:=⟨b15,p12⟩) atlas15 o12 (consOK (r:=⟨b16,p13⟩) atlas16 o13 (consOK (r:=⟨b17,p14⟩) atlas17 o14 nilOK))))) (by decide +kernel)
def row13_0 : List Row := [⟨b03,p11⟩,⟨b04,p12⟩,⟨b05,p13⟩,⟨b06,p14⟩,⟨b07,p15⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check13_0 : Done 3113510400 310 13 13 0 :=
  finish (rs:=row13_0) (by decide) (by decide) (consOK (r:=⟨b03,p11⟩) atlas03 o11 (consOK (r:=⟨b04,p12⟩) atlas04 o12 (consOK (r:=⟨b05,p13⟩) atlas05 o13 (consOK (r:=⟨b06,p14⟩) atlas06 o14 (consOK (r:=⟨b07,p15⟩) atlas07 o15 nilOK))))) (by decide +kernel)
def row13_1 : List Row := [⟨b13,p11⟩,⟨b14,p12⟩,⟨b15,p13⟩,⟨b16,p14⟩,⟨b17,p15⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check13_1 : Done 3113510400 310 13 13 1 :=
  finish (rs:=row13_1) (by decide) (by decide) (consOK (r:=⟨b13,p11⟩) atlas13 o11 (consOK (r:=⟨b14,p12⟩) atlas14 o12 (consOK (r:=⟨b15,p13⟩) atlas15 o13 (consOK (r:=⟨b16,p14⟩) atlas16 o14 (consOK (r:=⟨b17,p15⟩) atlas17 o15 nilOK))))) (by decide +kernel)
def row14_0 : List Row := [⟨b03,p12⟩,⟨b04,p13⟩,⟨b05,p14⟩,⟨b06,p15⟩,⟨b07,p16⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check14_0 : Done 3113510400 310 13 14 0 :=
  finish (rs:=row14_0) (by decide) (by decide) (consOK (r:=⟨b03,p12⟩) atlas03 o12 (consOK (r:=⟨b04,p13⟩) atlas04 o13 (consOK (r:=⟨b05,p14⟩) atlas05 o14 (consOK (r:=⟨b06,p15⟩) atlas06 o15 (consOK (r:=⟨b07,p16⟩) atlas07 o16 nilOK))))) (by decide +kernel)
def row14_1 : List Row := [⟨b13,p12⟩,⟨b14,p13⟩,⟨b15,p14⟩,⟨b16,p15⟩,⟨b17,p16⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check14_1 : Done 3113510400 310 13 14 1 :=
  finish (rs:=row14_1) (by decide) (by decide) (consOK (r:=⟨b13,p12⟩) atlas13 o12 (consOK (r:=⟨b14,p13⟩) atlas14 o13 (consOK (r:=⟨b15,p14⟩) atlas15 o14 (consOK (r:=⟨b16,p15⟩) atlas16 o15 (consOK (r:=⟨b17,p16⟩) atlas17 o16 nilOK))))) (by decide +kernel)
def row15_0 : List Row := [⟨b03,p13⟩,⟨b04,p14⟩,⟨b05,p15⟩,⟨b06,p16⟩,⟨b07,p17⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check15_0 : Done 3113510400 310 13 15 0 :=
  finish (rs:=row15_0) (by decide) (by decide) (consOK (r:=⟨b03,p13⟩) atlas03 o13 (consOK (r:=⟨b04,p14⟩) atlas04 o14 (consOK (r:=⟨b05,p15⟩) atlas05 o15 (consOK (r:=⟨b06,p16⟩) atlas06 o16 (consOK (r:=⟨b07,p17⟩) atlas07 o17 nilOK))))) (by decide +kernel)
def row15_1 : List Row := [⟨b13,p13⟩,⟨b14,p14⟩,⟨b15,p15⟩,⟨b16,p16⟩,⟨b17,p17⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check15_1 : Done 3113510400 310 13 15 1 :=
  finish (rs:=row15_1) (by decide) (by decide) (consOK (r:=⟨b13,p13⟩) atlas13 o13 (consOK (r:=⟨b14,p14⟩) atlas14 o14 (consOK (r:=⟨b15,p15⟩) atlas15 o15 (consOK (r:=⟨b16,p16⟩) atlas16 o16 (consOK (r:=⟨b17,p17⟩) atlas17 o17 nilOK))))) (by decide +kernel)
def row16_0 : List Row := [⟨b03,p14⟩,⟨b04,p15⟩,⟨b05,p16⟩,⟨b06,p17⟩,⟨b07,p18⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check16_0 : Done 3113510400 310 13 16 0 :=
  finish (rs:=row16_0) (by decide) (by decide) (consOK (r:=⟨b03,p14⟩) atlas03 o14 (consOK (r:=⟨b04,p15⟩) atlas04 o15 (consOK (r:=⟨b05,p16⟩) atlas05 o16 (consOK (r:=⟨b06,p17⟩) atlas06 o17 (consOK (r:=⟨b07,p18⟩) atlas07 o18 nilOK))))) (by decide +kernel)
def row16_1 : List Row := [⟨b13,p14⟩,⟨b14,p15⟩,⟨b15,p16⟩,⟨b16,p17⟩,⟨b17,p18⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check16_1 : Done 3113510400 310 13 16 1 :=
  finish (rs:=row16_1) (by decide) (by decide) (consOK (r:=⟨b13,p14⟩) atlas13 o14 (consOK (r:=⟨b14,p15⟩) atlas14 o15 (consOK (r:=⟨b15,p16⟩) atlas15 o16 (consOK (r:=⟨b16,p17⟩) atlas16 o17 (consOK (r:=⟨b17,p18⟩) atlas17 o18 nilOK))))) (by decide +kernel)
def row17_0 : List Row := [⟨b03,p15⟩,⟨b04,p16⟩,⟨b05,p17⟩,⟨b06,p18⟩,⟨b07,p19⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check17_0 : Done 3113510400 310 13 17 0 :=
  finish (rs:=row17_0) (by decide) (by decide) (consOK (r:=⟨b03,p15⟩) atlas03 o15 (consOK (r:=⟨b04,p16⟩) atlas04 o16 (consOK (r:=⟨b05,p17⟩) atlas05 o17 (consOK (r:=⟨b06,p18⟩) atlas06 o18 (consOK (r:=⟨b07,p19⟩) atlas07 o19 nilOK))))) (by decide +kernel)
def row17_1 : List Row := [⟨b13,p15⟩,⟨b14,p16⟩,⟨b15,p17⟩,⟨b16,p18⟩,⟨b17,p19⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check17_1 : Done 3113510400 310 13 17 1 :=
  finish (rs:=row17_1) (by decide) (by decide) (consOK (r:=⟨b13,p15⟩) atlas13 o15 (consOK (r:=⟨b14,p16⟩) atlas14 o16 (consOK (r:=⟨b15,p17⟩) atlas15 o17 (consOK (r:=⟨b16,p18⟩) atlas16 o18 (consOK (r:=⟨b17,p19⟩) atlas17 o19 nilOK))))) (by decide +kernel)
def row18_0 : List Row := [⟨b03,p16⟩,⟨b04,p17⟩,⟨b05,p18⟩,⟨b06,p19⟩,⟨b07,p20⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check18_0 : Done 3113510400 310 13 18 0 :=
  finish (rs:=row18_0) (by decide) (by decide) (consOK (r:=⟨b03,p16⟩) atlas03 o16 (consOK (r:=⟨b04,p17⟩) atlas04 o17 (consOK (r:=⟨b05,p18⟩) atlas05 o18 (consOK (r:=⟨b06,p19⟩) atlas06 o19 (consOK (r:=⟨b07,p20⟩) atlas07 o20 nilOK))))) (by decide +kernel)
def row18_1 : List Row := [⟨b13,p16⟩,⟨b14,p17⟩,⟨b15,p18⟩,⟨b16,p19⟩,⟨b17,p20⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check18_1 : Done 3113510400 310 13 18 1 :=
  finish (rs:=row18_1) (by decide) (by decide) (consOK (r:=⟨b13,p16⟩) atlas13 o16 (consOK (r:=⟨b14,p17⟩) atlas14 o17 (consOK (r:=⟨b15,p18⟩) atlas15 o18 (consOK (r:=⟨b16,p19⟩) atlas16 o19 (consOK (r:=⟨b17,p20⟩) atlas17 o20 nilOK))))) (by decide +kernel)
def row19_0 : List Row := [⟨b03,p17⟩,⟨b04,p18⟩,⟨b05,p19⟩,⟨b06,p20⟩,⟨b07,p21⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check19_0 : Done 3113510400 310 13 19 0 :=
  finish (rs:=row19_0) (by decide) (by decide) (consOK (r:=⟨b03,p17⟩) atlas03 o17 (consOK (r:=⟨b04,p18⟩) atlas04 o18 (consOK (r:=⟨b05,p19⟩) atlas05 o19 (consOK (r:=⟨b06,p20⟩) atlas06 o20 (consOK (r:=⟨b07,p21⟩) atlas07 o21 nilOK))))) (by decide +kernel)
def row19_1 : List Row := [⟨b13,p17⟩,⟨b14,p18⟩,⟨b15,p19⟩,⟨b16,p20⟩,⟨b17,p21⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check19_1 : Done 3113510400 310 13 19 1 :=
  finish (rs:=row19_1) (by decide) (by decide) (consOK (r:=⟨b13,p17⟩) atlas13 o17 (consOK (r:=⟨b14,p18⟩) atlas14 o18 (consOK (r:=⟨b15,p19⟩) atlas15 o19 (consOK (r:=⟨b16,p20⟩) atlas16 o20 (consOK (r:=⟨b17,p21⟩) atlas17 o21 nilOK))))) (by decide +kernel)
def row20_0 : List Row := [⟨b03,p18⟩,⟨b04,p19⟩,⟨b05,p20⟩,⟨b06,p21⟩,⟨b07,p22⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check20_0 : Done 3113510400 310 13 20 0 :=
  finish (rs:=row20_0) (by decide) (by decide) (consOK (r:=⟨b03,p18⟩) atlas03 o18 (consOK (r:=⟨b04,p19⟩) atlas04 o19 (consOK (r:=⟨b05,p20⟩) atlas05 o20 (consOK (r:=⟨b06,p21⟩) atlas06 o21 (consOK (r:=⟨b07,p22⟩) atlas07 o22 nilOK))))) (by decide +kernel)
def row20_1 : List Row := [⟨b13,p18⟩,⟨b14,p19⟩,⟨b15,p20⟩,⟨b16,p21⟩,⟨b17,p22⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check20_1 : Done 3113510400 310 13 20 1 :=
  finish (rs:=row20_1) (by decide) (by decide) (consOK (r:=⟨b13,p18⟩) atlas13 o18 (consOK (r:=⟨b14,p19⟩) atlas14 o19 (consOK (r:=⟨b15,p20⟩) atlas15 o20 (consOK (r:=⟨b16,p21⟩) atlas16 o21 (consOK (r:=⟨b17,p22⟩) atlas17 o22 nilOK))))) (by decide +kernel)
def row21_0 : List Row := [⟨b03,p19⟩,⟨b04,p20⟩,⟨b05,p21⟩,⟨b06,p22⟩,⟨b07,p23⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check21_0 : Done 3113510400 310 13 21 0 :=
  finish (rs:=row21_0) (by decide) (by decide) (consOK (r:=⟨b03,p19⟩) atlas03 o19 (consOK (r:=⟨b04,p20⟩) atlas04 o20 (consOK (r:=⟨b05,p21⟩) atlas05 o21 (consOK (r:=⟨b06,p22⟩) atlas06 o22 (consOK (r:=⟨b07,p23⟩) atlas07 o23 nilOK))))) (by decide +kernel)
def row21_1 : List Row := [⟨b13,p19⟩,⟨b14,p20⟩,⟨b15,p21⟩,⟨b16,p22⟩,⟨b17,p23⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check21_1 : Done 3113510400 310 13 21 1 :=
  finish (rs:=row21_1) (by decide) (by decide) (consOK (r:=⟨b13,p19⟩) atlas13 o19 (consOK (r:=⟨b14,p20⟩) atlas14 o20 (consOK (r:=⟨b15,p21⟩) atlas15 o21 (consOK (r:=⟨b16,p22⟩) atlas16 o22 (consOK (r:=⟨b17,p23⟩) atlas17 o23 nilOK))))) (by decide +kernel)
def row22_0 : List Row := [⟨b03,p20⟩,⟨b04,p21⟩,⟨b05,p22⟩,⟨b06,p23⟩,⟨b07,p24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check22_0 : Done 3113510400 310 13 22 0 :=
  finish (rs:=row22_0) (by decide) (by decide) (consOK (r:=⟨b03,p20⟩) atlas03 o20 (consOK (r:=⟨b04,p21⟩) atlas04 o21 (consOK (r:=⟨b05,p22⟩) atlas05 o22 (consOK (r:=⟨b06,p23⟩) atlas06 o23 (consOK (r:=⟨b07,p24⟩) atlas07 o24 nilOK))))) (by decide +kernel)
def row22_1 : List Row := [⟨b13,p20⟩,⟨b14,p21⟩,⟨b15,p22⟩,⟨b16,p23⟩,⟨b17,p24⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check22_1 : Done 3113510400 310 13 22 1 :=
  finish (rs:=row22_1) (by decide) (by decide) (consOK (r:=⟨b13,p20⟩) atlas13 o20 (consOK (r:=⟨b14,p21⟩) atlas14 o21 (consOK (r:=⟨b15,p22⟩) atlas15 o22 (consOK (r:=⟨b16,p23⟩) atlas16 o23 (consOK (r:=⟨b17,p24⟩) atlas17 o24 nilOK))))) (by decide +kernel)
def row23_0 : List Row := [⟨b03,p21⟩,⟨b04,p22⟩,⟨b05,p23⟩,⟨b06,p24⟩,⟨b07,p25⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check23_0 : Done 3113510400 310 13 23 0 :=
  finish (rs:=row23_0) (by decide) (by decide) (consOK (r:=⟨b03,p21⟩) atlas03 o21 (consOK (r:=⟨b04,p22⟩) atlas04 o22 (consOK (r:=⟨b05,p23⟩) atlas05 o23 (consOK (r:=⟨b06,p24⟩) atlas06 o24 (consOK (r:=⟨b07,p25⟩) atlas07 o25 nilOK))))) (by decide +kernel)
def row23_1 : List Row := [⟨b13,p21⟩,⟨b14,p22⟩,⟨b15,p23⟩,⟨b16,p24⟩,⟨b17,p25⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check23_1 : Done 3113510400 310 13 23 1 :=
  finish (rs:=row23_1) (by decide) (by decide) (consOK (r:=⟨b13,p21⟩) atlas13 o21 (consOK (r:=⟨b14,p22⟩) atlas14 o22 (consOK (r:=⟨b15,p23⟩) atlas15 o23 (consOK (r:=⟨b16,p24⟩) atlas16 o24 (consOK (r:=⟨b17,p25⟩) atlas17 o25 nilOK))))) (by decide +kernel)
def row24_0 : List Row := [⟨b03,p22⟩,⟨b04,p23⟩,⟨b05,p24⟩,⟨b06,p25⟩,⟨b07,p26⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check24_0 : Done 3113510400 310 13 24 0 :=
  finish (rs:=row24_0) (by decide) (by decide) (consOK (r:=⟨b03,p22⟩) atlas03 o22 (consOK (r:=⟨b04,p23⟩) atlas04 o23 (consOK (r:=⟨b05,p24⟩) atlas05 o24 (consOK (r:=⟨b06,p25⟩) atlas06 o25 (consOK (r:=⟨b07,p26⟩) atlas07 o26 nilOK))))) (by decide +kernel)
def row24_1 : List Row := [⟨b13,p22⟩,⟨b14,p23⟩,⟨b15,p24⟩,⟨b16,p25⟩,⟨b17,p26⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check24_1 : Done 3113510400 310 13 24 1 :=
  finish (rs:=row24_1) (by decide) (by decide) (consOK (r:=⟨b13,p22⟩) atlas13 o22 (consOK (r:=⟨b14,p23⟩) atlas14 o23 (consOK (r:=⟨b15,p24⟩) atlas15 o24 (consOK (r:=⟨b16,p25⟩) atlas16 o25 (consOK (r:=⟨b17,p26⟩) atlas17 o26 nilOK))))) (by decide +kernel)
def row25_0 : List Row := [⟨b03,p23⟩,⟨b04,p24⟩,⟨b05,p25⟩,⟨b06,p26⟩,⟨b07,p27⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check25_0 : Done 3113510400 310 13 25 0 :=
  finish (rs:=row25_0) (by decide) (by decide) (consOK (r:=⟨b03,p23⟩) atlas03 o23 (consOK (r:=⟨b04,p24⟩) atlas04 o24 (consOK (r:=⟨b05,p25⟩) atlas05 o25 (consOK (r:=⟨b06,p26⟩) atlas06 o26 (consOK (r:=⟨b07,p27⟩) atlas07 o27 nilOK))))) (by decide +kernel)
def row25_1 : List Row := [⟨b13,p23⟩,⟨b14,p24⟩,⟨b15,p25⟩,⟨b16,p26⟩,⟨b17,p27⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check25_1 : Done 3113510400 310 13 25 1 :=
  finish (rs:=row25_1) (by decide) (by decide) (consOK (r:=⟨b13,p23⟩) atlas13 o23 (consOK (r:=⟨b14,p24⟩) atlas14 o24 (consOK (r:=⟨b15,p25⟩) atlas15 o25 (consOK (r:=⟨b16,p26⟩) atlas16 o26 (consOK (r:=⟨b17,p27⟩) atlas17 o27 nilOK))))) (by decide +kernel)
def row26_0 : List Row := [⟨b03,p24⟩,⟨b04,p25⟩,⟨b05,p26⟩,⟨b06,p27⟩,⟨b07,p28⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check26_0 : Done 3113510400 310 13 26 0 :=
  finish (rs:=row26_0) (by decide) (by decide) (consOK (r:=⟨b03,p24⟩) atlas03 o24 (consOK (r:=⟨b04,p25⟩) atlas04 o25 (consOK (r:=⟨b05,p26⟩) atlas05 o26 (consOK (r:=⟨b06,p27⟩) atlas06 o27 (consOK (r:=⟨b07,p28⟩) atlas07 o28 nilOK))))) (by decide +kernel)
def row26_1 : List Row := [⟨b13,p24⟩,⟨b14,p25⟩,⟨b15,p26⟩,⟨b16,p27⟩,⟨b17,p28⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check26_1 : Done 3113510400 310 13 26 1 :=
  finish (rs:=row26_1) (by decide) (by decide) (consOK (r:=⟨b13,p24⟩) atlas13 o24 (consOK (r:=⟨b14,p25⟩) atlas14 o25 (consOK (r:=⟨b15,p26⟩) atlas15 o26 (consOK (r:=⟨b16,p27⟩) atlas16 o27 (consOK (r:=⟨b17,p28⟩) atlas17 o28 nilOK))))) (by decide +kernel)
def row27_0 : List Row := [⟨b03,p25⟩,⟨b04,p26⟩,⟨b05,p27⟩,⟨b06,p28⟩,⟨b07,p29⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check27_0 : Done 3113510400 310 13 27 0 :=
  finish (rs:=row27_0) (by decide) (by decide) (consOK (r:=⟨b03,p25⟩) atlas03 o25 (consOK (r:=⟨b04,p26⟩) atlas04 o26 (consOK (r:=⟨b05,p27⟩) atlas05 o27 (consOK (r:=⟨b06,p28⟩) atlas06 o28 (consOK (r:=⟨b07,p29⟩) atlas07 o29 nilOK))))) (by decide +kernel)
def row27_1 : List Row := [⟨b13,p25⟩,⟨b14,p26⟩,⟨b15,p27⟩,⟨b16,p28⟩,⟨b17,p29⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check27_1 : Done 3113510400 310 13 27 1 :=
  finish (rs:=row27_1) (by decide) (by decide) (consOK (r:=⟨b13,p25⟩) atlas13 o25 (consOK (r:=⟨b14,p26⟩) atlas14 o26 (consOK (r:=⟨b15,p27⟩) atlas15 o27 (consOK (r:=⟨b16,p28⟩) atlas16 o28 (consOK (r:=⟨b17,p29⟩) atlas17 o29 nilOK))))) (by decide +kernel)
def row28_0 : List Row := [⟨b03,p26⟩,⟨b04,p27⟩,⟨b05,p28⟩,⟨b06,p29⟩,⟨b07,p30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check28_0 : Done 3113510400 310 13 28 0 :=
  finish (rs:=row28_0) (by decide) (by decide) (consOK (r:=⟨b03,p26⟩) atlas03 o26 (consOK (r:=⟨b04,p27⟩) atlas04 o27 (consOK (r:=⟨b05,p28⟩) atlas05 o28 (consOK (r:=⟨b06,p29⟩) atlas06 o29 (consOK (r:=⟨b07,p30⟩) atlas07 o30 nilOK))))) (by decide +kernel)
def row28_1 : List Row := [⟨b13,p26⟩,⟨b14,p27⟩,⟨b15,p28⟩,⟨b16,p29⟩,⟨b17,p30⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check28_1 : Done 3113510400 310 13 28 1 :=
  finish (rs:=row28_1) (by decide) (by decide) (consOK (r:=⟨b13,p26⟩) atlas13 o26 (consOK (r:=⟨b14,p27⟩) atlas14 o27 (consOK (r:=⟨b15,p28⟩) atlas15 o28 (consOK (r:=⟨b16,p29⟩) atlas16 o29 (consOK (r:=⟨b17,p30⟩) atlas17 o30 nilOK))))) (by decide +kernel)
def row29_0 : List Row := [⟨b03,p27⟩,⟨b04,p28⟩,⟨b05,p29⟩,⟨b06,p30⟩,⟨b07,p31⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check29_0 : Done 3113510400 310 13 29 0 :=
  finish (rs:=row29_0) (by decide) (by decide) (consOK (r:=⟨b03,p27⟩) atlas03 o27 (consOK (r:=⟨b04,p28⟩) atlas04 o28 (consOK (r:=⟨b05,p29⟩) atlas05 o29 (consOK (r:=⟨b06,p30⟩) atlas06 o30 (consOK (r:=⟨b07,p31⟩) atlas07 o31 nilOK))))) (by decide +kernel)
def row29_1 : List Row := [⟨b13,p27⟩,⟨b14,p28⟩,⟨b15,p29⟩,⟨b16,p30⟩,⟨b17,p31⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check29_1 : Done 3113510400 310 13 29 1 :=
  finish (rs:=row29_1) (by decide) (by decide) (consOK (r:=⟨b13,p27⟩) atlas13 o27 (consOK (r:=⟨b14,p28⟩) atlas14 o28 (consOK (r:=⟨b15,p29⟩) atlas15 o29 (consOK (r:=⟨b16,p30⟩) atlas16 o30 (consOK (r:=⟨b17,p31⟩) atlas17 o31 nilOK))))) (by decide +kernel)
def row30_0 : List Row := [⟨b03,p28⟩,⟨b04,p29⟩,⟨b05,p30⟩,⟨b06,p31⟩,⟨b07,p32⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check30_0 : Done 3113510400 310 13 30 0 :=
  finish (rs:=row30_0) (by decide) (by decide) (consOK (r:=⟨b03,p28⟩) atlas03 o28 (consOK (r:=⟨b04,p29⟩) atlas04 o29 (consOK (r:=⟨b05,p30⟩) atlas05 o30 (consOK (r:=⟨b06,p31⟩) atlas06 o31 (consOK (r:=⟨b07,p32⟩) atlas07 o32 nilOK))))) (by decide +kernel)
def row30_1 : List Row := [⟨b13,p28⟩,⟨b14,p29⟩,⟨b15,p30⟩,⟨b16,p31⟩,⟨b17,p32⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check30_1 : Done 3113510400 310 13 30 1 :=
  finish (rs:=row30_1) (by decide) (by decide) (consOK (r:=⟨b13,p28⟩) atlas13 o28 (consOK (r:=⟨b14,p29⟩) atlas14 o29 (consOK (r:=⟨b15,p30⟩) atlas15 o30 (consOK (r:=⟨b16,p31⟩) atlas16 o31 (consOK (r:=⟨b17,p32⟩) atlas17 o32 nilOK))))) (by decide +kernel)
def row31_0 : List Row := [⟨b03,p29⟩,⟨b04,p30⟩,⟨b05,p31⟩,⟨b06,p32⟩,⟨b07,p33⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check31_0 : Done 3113510400 310 13 31 0 :=
  finish (rs:=row31_0) (by decide) (by decide) (consOK (r:=⟨b03,p29⟩) atlas03 o29 (consOK (r:=⟨b04,p30⟩) atlas04 o30 (consOK (r:=⟨b05,p31⟩) atlas05 o31 (consOK (r:=⟨b06,p32⟩) atlas06 o32 (consOK (r:=⟨b07,p33⟩) atlas07 o33 nilOK))))) (by decide +kernel)
def row31_1 : List Row := [⟨b13,p29⟩,⟨b14,p30⟩,⟨b15,p31⟩,⟨b16,p32⟩,⟨b17,p33⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check31_1 : Done 3113510400 310 13 31 1 :=
  finish (rs:=row31_1) (by decide) (by decide) (consOK (r:=⟨b13,p29⟩) atlas13 o29 (consOK (r:=⟨b14,p30⟩) atlas14 o30 (consOK (r:=⟨b15,p31⟩) atlas15 o31 (consOK (r:=⟨b16,p32⟩) atlas16 o32 (consOK (r:=⟨b17,p33⟩) atlas17 o33 nilOK))))) (by decide +kernel)
def row32_0 : List Row := [⟨b03,p30⟩,⟨b04,p31⟩,⟨b05,p32⟩,⟨b06,p33⟩,⟨b07,p34⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check32_0 : Done 3113510400 310 13 32 0 :=
  finish (rs:=row32_0) (by decide) (by decide) (consOK (r:=⟨b03,p30⟩) atlas03 o30 (consOK (r:=⟨b04,p31⟩) atlas04 o31 (consOK (r:=⟨b05,p32⟩) atlas05 o32 (consOK (r:=⟨b06,p33⟩) atlas06 o33 (consOK (r:=⟨b07,p34⟩) atlas07 o34 nilOK))))) (by decide +kernel)
def row32_1 : List Row := [⟨b13,p30⟩,⟨b14,p31⟩,⟨b15,p32⟩,⟨b16,p33⟩,⟨b17,p34⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check32_1 : Done 3113510400 310 13 32 1 :=
  finish (rs:=row32_1) (by decide) (by decide) (consOK (r:=⟨b13,p30⟩) atlas13 o30 (consOK (r:=⟨b14,p31⟩) atlas14 o31 (consOK (r:=⟨b15,p32⟩) atlas15 o32 (consOK (r:=⟨b16,p33⟩) atlas16 o33 (consOK (r:=⟨b17,p34⟩) atlas17 o34 nilOK))))) (by decide +kernel)
def row33_0 : List Row := [⟨b03,p31⟩,⟨b04,p32⟩,⟨b05,p33⟩,⟨b06,p34⟩,⟨b07,p35⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check33_0 : Done 3113510400 310 13 33 0 :=
  finish (rs:=row33_0) (by decide) (by decide) (consOK (r:=⟨b03,p31⟩) atlas03 o31 (consOK (r:=⟨b04,p32⟩) atlas04 o32 (consOK (r:=⟨b05,p33⟩) atlas05 o33 (consOK (r:=⟨b06,p34⟩) atlas06 o34 (consOK (r:=⟨b07,p35⟩) atlas07 o35 nilOK))))) (by decide +kernel)
def row33_1 : List Row := [⟨b13,p31⟩,⟨b14,p32⟩,⟨b15,p33⟩,⟨b16,p34⟩,⟨b17,p35⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check33_1 : Done 3113510400 310 13 33 1 :=
  finish (rs:=row33_1) (by decide) (by decide) (consOK (r:=⟨b13,p31⟩) atlas13 o31 (consOK (r:=⟨b14,p32⟩) atlas14 o32 (consOK (r:=⟨b15,p33⟩) atlas15 o33 (consOK (r:=⟨b16,p34⟩) atlas16 o34 (consOK (r:=⟨b17,p35⟩) atlas17 o35 nilOK))))) (by decide +kernel)
def row34_0 : List Row := [⟨b03,p32⟩,⟨b04,p33⟩,⟨b05,p34⟩,⟨b06,p35⟩,⟨b07,p36⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check34_0 : Done 3113510400 310 13 34 0 :=
  finish (rs:=row34_0) (by decide) (by decide) (consOK (r:=⟨b03,p32⟩) atlas03 o32 (consOK (r:=⟨b04,p33⟩) atlas04 o33 (consOK (r:=⟨b05,p34⟩) atlas05 o34 (consOK (r:=⟨b06,p35⟩) atlas06 o35 (consOK (r:=⟨b07,p36⟩) atlas07 o36 nilOK))))) (by decide +kernel)
def row34_1 : List Row := [⟨b13,p32⟩,⟨b14,p33⟩,⟨b15,p34⟩,⟨b16,p35⟩,⟨b17,p36⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check34_1 : Done 3113510400 310 13 34 1 :=
  finish (rs:=row34_1) (by decide) (by decide) (consOK (r:=⟨b13,p32⟩) atlas13 o32 (consOK (r:=⟨b14,p33⟩) atlas14 o33 (consOK (r:=⟨b15,p34⟩) atlas15 o34 (consOK (r:=⟨b16,p35⟩) atlas16 o35 (consOK (r:=⟨b17,p36⟩) atlas17 o36 nilOK))))) (by decide +kernel)
def row35_0 : List Row := [⟨b03,p33⟩,⟨b04,p34⟩,⟨b05,p35⟩,⟨b06,p36⟩,⟨b07,p37⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check35_0 : Done 3113510400 310 13 35 0 :=
  finish (rs:=row35_0) (by decide) (by decide) (consOK (r:=⟨b03,p33⟩) atlas03 o33 (consOK (r:=⟨b04,p34⟩) atlas04 o34 (consOK (r:=⟨b05,p35⟩) atlas05 o35 (consOK (r:=⟨b06,p36⟩) atlas06 o36 (consOK (r:=⟨b07,p37⟩) atlas07 o37 nilOK))))) (by decide +kernel)
def row35_1 : List Row := [⟨b13,p33⟩,⟨b14,p34⟩,⟨b15,p35⟩,⟨b16,p36⟩,⟨b17,p37⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check35_1 : Done 3113510400 310 13 35 1 :=
  finish (rs:=row35_1) (by decide) (by decide) (consOK (r:=⟨b13,p33⟩) atlas13 o33 (consOK (r:=⟨b14,p34⟩) atlas14 o34 (consOK (r:=⟨b15,p35⟩) atlas15 o35 (consOK (r:=⟨b16,p36⟩) atlas16 o36 (consOK (r:=⟨b17,p37⟩) atlas17 o37 nilOK))))) (by decide +kernel)
def row36_0 : List Row := [⟨b03,p34⟩,⟨b04,p35⟩,⟨b05,p36⟩,⟨b06,p37⟩,⟨b07,p38⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check36_0 : Done 3113510400 310 13 36 0 :=
  finish (rs:=row36_0) (by decide) (by decide) (consOK (r:=⟨b03,p34⟩) atlas03 o34 (consOK (r:=⟨b04,p35⟩) atlas04 o35 (consOK (r:=⟨b05,p36⟩) atlas05 o36 (consOK (r:=⟨b06,p37⟩) atlas06 o37 (consOK (r:=⟨b07,p38⟩) atlas07 o38 nilOK))))) (by decide +kernel)
def row36_1 : List Row := [⟨b13,p34⟩,⟨b14,p35⟩,⟨b15,p36⟩,⟨b16,p37⟩,⟨b17,p38⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check36_1 : Done 3113510400 310 13 36 1 :=
  finish (rs:=row36_1) (by decide) (by decide) (consOK (r:=⟨b13,p34⟩) atlas13 o34 (consOK (r:=⟨b14,p35⟩) atlas14 o35 (consOK (r:=⟨b15,p36⟩) atlas15 o36 (consOK (r:=⟨b16,p37⟩) atlas16 o37 (consOK (r:=⟨b17,p38⟩) atlas17 o38 nilOK))))) (by decide +kernel)
def row37_0 : List Row := [⟨b03,p35⟩,⟨b04,p36⟩,⟨b05,p37⟩,⟨b06,p38⟩,⟨b07,p39⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check37_0 : Done 3113510400 310 13 37 0 :=
  finish (rs:=row37_0) (by decide) (by decide) (consOK (r:=⟨b03,p35⟩) atlas03 o35 (consOK (r:=⟨b04,p36⟩) atlas04 o36 (consOK (r:=⟨b05,p37⟩) atlas05 o37 (consOK (r:=⟨b06,p38⟩) atlas06 o38 (consOK (r:=⟨b07,p39⟩) atlas07 o39 nilOK))))) (by decide +kernel)
def row37_1 : List Row := [⟨b13,p35⟩,⟨b14,p36⟩,⟨b15,p37⟩,⟨b16,p38⟩,⟨b17,p39⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check37_1 : Done 3113510400 310 13 37 1 :=
  finish (rs:=row37_1) (by decide) (by decide) (consOK (r:=⟨b13,p35⟩) atlas13 o35 (consOK (r:=⟨b14,p36⟩) atlas14 o36 (consOK (r:=⟨b15,p37⟩) atlas15 o37 (consOK (r:=⟨b16,p38⟩) atlas16 o38 (consOK (r:=⟨b17,p39⟩) atlas17 o39 nilOK))))) (by decide +kernel)
def row38_0 : List Row := [⟨b03,p36⟩,⟨b04,p37⟩,⟨b05,p38⟩,⟨b06,p39⟩,⟨b07,p40⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check38_0 : Done 3113510400 310 13 38 0 :=
  finish (rs:=row38_0) (by decide) (by decide) (consOK (r:=⟨b03,p36⟩) atlas03 o36 (consOK (r:=⟨b04,p37⟩) atlas04 o37 (consOK (r:=⟨b05,p38⟩) atlas05 o38 (consOK (r:=⟨b06,p39⟩) atlas06 o39 (consOK (r:=⟨b07,p40⟩) atlas07 o40 nilOK))))) (by decide +kernel)
def row38_1 : List Row := [⟨b13,p36⟩,⟨b14,p37⟩,⟨b15,p38⟩,⟨b16,p39⟩,⟨b17,p40⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check38_1 : Done 3113510400 310 13 38 1 :=
  finish (rs:=row38_1) (by decide) (by decide) (consOK (r:=⟨b13,p36⟩) atlas13 o36 (consOK (r:=⟨b14,p37⟩) atlas14 o37 (consOK (r:=⟨b15,p38⟩) atlas15 o38 (consOK (r:=⟨b16,p39⟩) atlas16 o39 (consOK (r:=⟨b17,p40⟩) atlas17 o40 nilOK))))) (by decide +kernel)
def row39_0 : List Row := [⟨b03,p37⟩,⟨b04,p38⟩,⟨b05,p39⟩,⟨b06,p40⟩,⟨b07,p41⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check39_0 : Done 3113510400 310 13 39 0 :=
  finish (rs:=row39_0) (by decide) (by decide) (consOK (r:=⟨b03,p37⟩) atlas03 o37 (consOK (r:=⟨b04,p38⟩) atlas04 o38 (consOK (r:=⟨b05,p39⟩) atlas05 o39 (consOK (r:=⟨b06,p40⟩) atlas06 o40 (consOK (r:=⟨b07,p41⟩) atlas07 o41 nilOK))))) (by decide +kernel)
def row39_1 : List Row := [⟨b13,p37⟩,⟨b14,p38⟩,⟨b15,p39⟩,⟨b16,p40⟩,⟨b17,p41⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check39_1 : Done 3113510400 310 13 39 1 :=
  finish (rs:=row39_1) (by decide) (by decide) (consOK (r:=⟨b13,p37⟩) atlas13 o37 (consOK (r:=⟨b14,p38⟩) atlas14 o38 (consOK (r:=⟨b15,p39⟩) atlas15 o39 (consOK (r:=⟨b16,p40⟩) atlas16 o40 (consOK (r:=⟨b17,p41⟩) atlas17 o41 nilOK))))) (by decide +kernel)
def row40_0 : List Row := [⟨b03,p38⟩,⟨b04,p39⟩,⟨b05,p40⟩,⟨b06,p41⟩,⟨b07,p42⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check40_0 : Done 3113510400 310 13 40 0 :=
  finish (rs:=row40_0) (by decide) (by decide) (consOK (r:=⟨b03,p38⟩) atlas03 o38 (consOK (r:=⟨b04,p39⟩) atlas04 o39 (consOK (r:=⟨b05,p40⟩) atlas05 o40 (consOK (r:=⟨b06,p41⟩) atlas06 o41 (consOK (r:=⟨b07,p42⟩) atlas07 o42 nilOK))))) (by decide +kernel)
def row40_1 : List Row := [⟨b13,p38⟩,⟨b14,p39⟩,⟨b15,p40⟩,⟨b16,p41⟩,⟨b17,p42⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check40_1 : Done 3113510400 310 13 40 1 :=
  finish (rs:=row40_1) (by decide) (by decide) (consOK (r:=⟨b13,p38⟩) atlas13 o38 (consOK (r:=⟨b14,p39⟩) atlas14 o39 (consOK (r:=⟨b15,p40⟩) atlas15 o40 (consOK (r:=⟨b16,p41⟩) atlas16 o41 (consOK (r:=⟨b17,p42⟩) atlas17 o42 nilOK))))) (by decide +kernel)
def row41_0 : List Row := [⟨b03,p39⟩,⟨b04,p40⟩,⟨b05,p41⟩,⟨b06,p42⟩,⟨b07,p43⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check41_0 : Done 3113510400 310 13 41 0 :=
  finish (rs:=row41_0) (by decide) (by decide) (consOK (r:=⟨b03,p39⟩) atlas03 o39 (consOK (r:=⟨b04,p40⟩) atlas04 o40 (consOK (r:=⟨b05,p41⟩) atlas05 o41 (consOK (r:=⟨b06,p42⟩) atlas06 o42 (consOK (r:=⟨b07,p43⟩) atlas07 o43 nilOK))))) (by decide +kernel)
def row41_1 : List Row := [⟨b13,p39⟩,⟨b14,p40⟩,⟨b15,p41⟩,⟨b16,p42⟩,⟨b17,p43⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check41_1 : Done 3113510400 310 13 41 1 :=
  finish (rs:=row41_1) (by decide) (by decide) (consOK (r:=⟨b13,p39⟩) atlas13 o39 (consOK (r:=⟨b14,p40⟩) atlas14 o40 (consOK (r:=⟨b15,p41⟩) atlas15 o41 (consOK (r:=⟨b16,p42⟩) atlas16 o42 (consOK (r:=⟨b17,p43⟩) atlas17 o43 nilOK))))) (by decide +kernel)
def row42_0 : List Row := [⟨b03,p40⟩,⟨b04,p41⟩,⟨b05,p42⟩,⟨b06,p43⟩,⟨b07,p44⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check42_0 : Done 3113510400 310 13 42 0 :=
  finish (rs:=row42_0) (by decide) (by decide) (consOK (r:=⟨b03,p40⟩) atlas03 o40 (consOK (r:=⟨b04,p41⟩) atlas04 o41 (consOK (r:=⟨b05,p42⟩) atlas05 o42 (consOK (r:=⟨b06,p43⟩) atlas06 o43 (consOK (r:=⟨b07,p44⟩) atlas07 o44 nilOK))))) (by decide +kernel)
def row42_1 : List Row := [⟨b13,p40⟩,⟨b14,p41⟩,⟨b15,p42⟩,⟨b16,p43⟩,⟨b17,p44⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check42_1 : Done 3113510400 310 13 42 1 :=
  finish (rs:=row42_1) (by decide) (by decide) (consOK (r:=⟨b13,p40⟩) atlas13 o40 (consOK (r:=⟨b14,p41⟩) atlas14 o41 (consOK (r:=⟨b15,p42⟩) atlas15 o42 (consOK (r:=⟨b16,p43⟩) atlas16 o43 (consOK (r:=⟨b17,p44⟩) atlas17 o44 nilOK))))) (by decide +kernel)
def row43_0 : List Row := [⟨b03,p41⟩,⟨b04,p42⟩,⟨b05,p43⟩,⟨b06,p44⟩,⟨b07,p45⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check43_0 : Done 3113510400 310 13 43 0 :=
  finish (rs:=row43_0) (by decide) (by decide) (consOK (r:=⟨b03,p41⟩) atlas03 o41 (consOK (r:=⟨b04,p42⟩) atlas04 o42 (consOK (r:=⟨b05,p43⟩) atlas05 o43 (consOK (r:=⟨b06,p44⟩) atlas06 o44 (consOK (r:=⟨b07,p45⟩) atlas07 o45 nilOK))))) (by decide +kernel)
def row43_1 : List Row := [⟨b13,p41⟩,⟨b14,p42⟩,⟨b15,p43⟩,⟨b16,p44⟩,⟨b17,p45⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check43_1 : Done 3113510400 310 13 43 1 :=
  finish (rs:=row43_1) (by decide) (by decide) (consOK (r:=⟨b13,p41⟩) atlas13 o41 (consOK (r:=⟨b14,p42⟩) atlas14 o42 (consOK (r:=⟨b15,p43⟩) atlas15 o43 (consOK (r:=⟨b16,p44⟩) atlas16 o44 (consOK (r:=⟨b17,p45⟩) atlas17 o45 nilOK))))) (by decide +kernel)
def row44_0 : List Row := [⟨b03,p42⟩,⟨b04,p43⟩,⟨b05,p44⟩,⟨b06,p45⟩,⟨b07,p46⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check44_0 : Done 3113510400 310 13 44 0 :=
  finish (rs:=row44_0) (by decide) (by decide) (consOK (r:=⟨b03,p42⟩) atlas03 o42 (consOK (r:=⟨b04,p43⟩) atlas04 o43 (consOK (r:=⟨b05,p44⟩) atlas05 o44 (consOK (r:=⟨b06,p45⟩) atlas06 o45 (consOK (r:=⟨b07,p46⟩) atlas07 o46 nilOK))))) (by decide +kernel)
def row44_1 : List Row := [⟨b13,p42⟩,⟨b14,p43⟩,⟨b15,p44⟩,⟨b16,p45⟩,⟨b17,p46⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check44_1 : Done 3113510400 310 13 44 1 :=
  finish (rs:=row44_1) (by decide) (by decide) (consOK (r:=⟨b13,p42⟩) atlas13 o42 (consOK (r:=⟨b14,p43⟩) atlas14 o43 (consOK (r:=⟨b15,p44⟩) atlas15 o44 (consOK (r:=⟨b16,p45⟩) atlas16 o45 (consOK (r:=⟨b17,p46⟩) atlas17 o46 nilOK))))) (by decide +kernel)
def row45_0 : List Row := [⟨b03,p43⟩,⟨b04,p44⟩,⟨b05,p45⟩,⟨b06,p46⟩,⟨b07,p47⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check45_0 : Done 3113510400 310 13 45 0 :=
  finish (rs:=row45_0) (by decide) (by decide) (consOK (r:=⟨b03,p43⟩) atlas03 o43 (consOK (r:=⟨b04,p44⟩) atlas04 o44 (consOK (r:=⟨b05,p45⟩) atlas05 o45 (consOK (r:=⟨b06,p46⟩) atlas06 o46 (consOK (r:=⟨b07,p47⟩) atlas07 o47 nilOK))))) (by decide +kernel)
def row45_1 : List Row := [⟨b13,p43⟩,⟨b14,p44⟩,⟨b15,p45⟩,⟨b16,p46⟩,⟨b17,p47⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check45_1 : Done 3113510400 310 13 45 1 :=
  finish (rs:=row45_1) (by decide) (by decide) (consOK (r:=⟨b13,p43⟩) atlas13 o43 (consOK (r:=⟨b14,p44⟩) atlas14 o44 (consOK (r:=⟨b15,p45⟩) atlas15 o45 (consOK (r:=⟨b16,p46⟩) atlas16 o46 (consOK (r:=⟨b17,p47⟩) atlas17 o47 nilOK))))) (by decide +kernel)
def row46_0 : List Row := [⟨b03,p44⟩,⟨b04,p45⟩,⟨b05,p46⟩,⟨b06,p47⟩,⟨b07,p48⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check46_0 : Done 3113510400 310 13 46 0 :=
  finish (rs:=row46_0) (by decide) (by decide) (consOK (r:=⟨b03,p44⟩) atlas03 o44 (consOK (r:=⟨b04,p45⟩) atlas04 o45 (consOK (r:=⟨b05,p46⟩) atlas05 o46 (consOK (r:=⟨b06,p47⟩) atlas06 o47 (consOK (r:=⟨b07,p48⟩) atlas07 o48 nilOK))))) (by decide +kernel)
def row46_1 : List Row := [⟨b13,p44⟩,⟨b14,p45⟩,⟨b15,p46⟩,⟨b16,p47⟩,⟨b17,p48⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check46_1 : Done 3113510400 310 13 46 1 :=
  finish (rs:=row46_1) (by decide) (by decide) (consOK (r:=⟨b13,p44⟩) atlas13 o44 (consOK (r:=⟨b14,p45⟩) atlas14 o45 (consOK (r:=⟨b15,p46⟩) atlas15 o46 (consOK (r:=⟨b16,p47⟩) atlas16 o47 (consOK (r:=⟨b17,p48⟩) atlas17 o48 nilOK))))) (by decide +kernel)
def row47_0 : List Row := [⟨b03,p45⟩,⟨b04,p46⟩,⟨b05,p47⟩,⟨b06,p48⟩,⟨b07,p49⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check47_0 : Done 3113510400 310 13 47 0 :=
  finish (rs:=row47_0) (by decide) (by decide) (consOK (r:=⟨b03,p45⟩) atlas03 o45 (consOK (r:=⟨b04,p46⟩) atlas04 o46 (consOK (r:=⟨b05,p47⟩) atlas05 o47 (consOK (r:=⟨b06,p48⟩) atlas06 o48 (consOK (r:=⟨b07,p49⟩) atlas07 o49 nilOK))))) (by decide +kernel)
def row47_1 : List Row := [⟨b13,p45⟩,⟨b14,p46⟩,⟨b15,p47⟩,⟨b16,p48⟩,⟨b17,p49⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check47_1 : Done 3113510400 310 13 47 1 :=
  finish (rs:=row47_1) (by decide) (by decide) (consOK (r:=⟨b13,p45⟩) atlas13 o45 (consOK (r:=⟨b14,p46⟩) atlas14 o46 (consOK (r:=⟨b15,p47⟩) atlas15 o47 (consOK (r:=⟨b16,p48⟩) atlas16 o48 (consOK (r:=⟨b17,p49⟩) atlas17 o49 nilOK))))) (by decide +kernel)
def row48_0 : List Row := [⟨b03,p46⟩,⟨b04,p47⟩,⟨b05,p48⟩,⟨b06,p49⟩,⟨b07,p50⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check48_0 : Done 3113510400 310 13 48 0 :=
  finish (rs:=row48_0) (by decide) (by decide) (consOK (r:=⟨b03,p46⟩) atlas03 o46 (consOK (r:=⟨b04,p47⟩) atlas04 o47 (consOK (r:=⟨b05,p48⟩) atlas05 o48 (consOK (r:=⟨b06,p49⟩) atlas06 o49 (consOK (r:=⟨b07,p50⟩) atlas07 o50 nilOK))))) (by decide +kernel)
def row48_1 : List Row := [⟨b13,p46⟩,⟨b14,p47⟩,⟨b15,p48⟩,⟨b16,p49⟩,⟨b17,p50⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check48_1 : Done 3113510400 310 13 48 1 :=
  finish (rs:=row48_1) (by decide) (by decide) (consOK (r:=⟨b13,p46⟩) atlas13 o46 (consOK (r:=⟨b14,p47⟩) atlas14 o47 (consOK (r:=⟨b15,p48⟩) atlas15 o48 (consOK (r:=⟨b16,p49⟩) atlas16 o49 (consOK (r:=⟨b17,p50⟩) atlas17 o50 nilOK))))) (by decide +kernel)
def row49_0 : List Row := [⟨b03,p47⟩,⟨b04,p48⟩,⟨b05,p49⟩,⟨b06,p50⟩,⟨b07,p51⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check49_0 : Done 3113510400 310 13 49 0 :=
  finish (rs:=row49_0) (by decide) (by decide) (consOK (r:=⟨b03,p47⟩) atlas03 o47 (consOK (r:=⟨b04,p48⟩) atlas04 o48 (consOK (r:=⟨b05,p49⟩) atlas05 o49 (consOK (r:=⟨b06,p50⟩) atlas06 o50 (consOK (r:=⟨b07,p51⟩) atlas07 o51 nilOK))))) (by decide +kernel)
def row49_1 : List Row := [⟨b13,p47⟩,⟨b14,p48⟩,⟨b15,p49⟩,⟨b16,p50⟩,⟨b17,p51⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check49_1 : Done 3113510400 310 13 49 1 :=
  finish (rs:=row49_1) (by decide) (by decide) (consOK (r:=⟨b13,p47⟩) atlas13 o47 (consOK (r:=⟨b14,p48⟩) atlas14 o48 (consOK (r:=⟨b15,p49⟩) atlas15 o49 (consOK (r:=⟨b16,p50⟩) atlas16 o50 (consOK (r:=⟨b17,p51⟩) atlas17 o51 nilOK))))) (by decide +kernel)
def row50_0 : List Row := [⟨b03,p48⟩,⟨b04,p49⟩,⟨b05,p50⟩,⟨b06,p51⟩,⟨b07,p52⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check50_0 : Done 3113510400 310 13 50 0 :=
  finish (rs:=row50_0) (by decide) (by decide) (consOK (r:=⟨b03,p48⟩) atlas03 o48 (consOK (r:=⟨b04,p49⟩) atlas04 o49 (consOK (r:=⟨b05,p50⟩) atlas05 o50 (consOK (r:=⟨b06,p51⟩) atlas06 o51 (consOK (r:=⟨b07,p52⟩) atlas07 o52 nilOK))))) (by decide +kernel)
def row50_1 : List Row := [⟨b13,p48⟩,⟨b14,p49⟩,⟨b15,p50⟩,⟨b16,p51⟩,⟨b17,p52⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check50_1 : Done 3113510400 310 13 50 1 :=
  finish (rs:=row50_1) (by decide) (by decide) (consOK (r:=⟨b13,p48⟩) atlas13 o48 (consOK (r:=⟨b14,p49⟩) atlas14 o49 (consOK (r:=⟨b15,p50⟩) atlas15 o50 (consOK (r:=⟨b16,p51⟩) atlas16 o51 (consOK (r:=⟨b17,p52⟩) atlas17 o52 nilOK))))) (by decide +kernel)
def row51_0 : List Row := [⟨b03,p49⟩,⟨b04,p50⟩,⟨b05,p51⟩,⟨b06,p52⟩,⟨b07,p53⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check51_0 : Done 3113510400 310 13 51 0 :=
  finish (rs:=row51_0) (by decide) (by decide) (consOK (r:=⟨b03,p49⟩) atlas03 o49 (consOK (r:=⟨b04,p50⟩) atlas04 o50 (consOK (r:=⟨b05,p51⟩) atlas05 o51 (consOK (r:=⟨b06,p52⟩) atlas06 o52 (consOK (r:=⟨b07,p53⟩) atlas07 o53 nilOK))))) (by decide +kernel)
def row51_1 : List Row := [⟨b13,p49⟩,⟨b14,p50⟩,⟨b15,p51⟩,⟨b16,p52⟩,⟨b17,p53⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check51_1 : Done 3113510400 310 13 51 1 :=
  finish (rs:=row51_1) (by decide) (by decide) (consOK (r:=⟨b13,p49⟩) atlas13 o49 (consOK (r:=⟨b14,p50⟩) atlas14 o50 (consOK (r:=⟨b15,p51⟩) atlas15 o51 (consOK (r:=⟨b16,p52⟩) atlas16 o52 (consOK (r:=⟨b17,p53⟩) atlas17 o53 nilOK))))) (by decide +kernel)
def row52_0 : List Row := [⟨b03,p50⟩,⟨b04,p51⟩,⟨b05,p52⟩,⟨b06,p53⟩,⟨b07,p54⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check52_0 : Done 3113510400 310 13 52 0 :=
  finish (rs:=row52_0) (by decide) (by decide) (consOK (r:=⟨b03,p50⟩) atlas03 o50 (consOK (r:=⟨b04,p51⟩) atlas04 o51 (consOK (r:=⟨b05,p52⟩) atlas05 o52 (consOK (r:=⟨b06,p53⟩) atlas06 o53 (consOK (r:=⟨b07,p54⟩) atlas07 o54 nilOK))))) (by decide +kernel)
def row52_1 : List Row := [⟨b13,p50⟩,⟨b14,p51⟩,⟨b15,p52⟩,⟨b16,p53⟩,⟨b17,p54⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check52_1 : Done 3113510400 310 13 52 1 :=
  finish (rs:=row52_1) (by decide) (by decide) (consOK (r:=⟨b13,p50⟩) atlas13 o50 (consOK (r:=⟨b14,p51⟩) atlas14 o51 (consOK (r:=⟨b15,p52⟩) atlas15 o52 (consOK (r:=⟨b16,p53⟩) atlas16 o53 (consOK (r:=⟨b17,p54⟩) atlas17 o54 nilOK))))) (by decide +kernel)
def row53_0 : List Row := [⟨b03,p51⟩,⟨b04,p52⟩,⟨b05,p53⟩,⟨b06,p54⟩,⟨b07,p55⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check53_0 : Done 3113510400 310 13 53 0 :=
  finish (rs:=row53_0) (by decide) (by decide) (consOK (r:=⟨b03,p51⟩) atlas03 o51 (consOK (r:=⟨b04,p52⟩) atlas04 o52 (consOK (r:=⟨b05,p53⟩) atlas05 o53 (consOK (r:=⟨b06,p54⟩) atlas06 o54 (consOK (r:=⟨b07,p55⟩) atlas07 o55 nilOK))))) (by decide +kernel)
def row53_1 : List Row := [⟨b13,p51⟩,⟨b14,p52⟩,⟨b15,p53⟩,⟨b16,p54⟩,⟨b17,p55⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check53_1 : Done 3113510400 310 13 53 1 :=
  finish (rs:=row53_1) (by decide) (by decide) (consOK (r:=⟨b13,p51⟩) atlas13 o51 (consOK (r:=⟨b14,p52⟩) atlas14 o52 (consOK (r:=⟨b15,p53⟩) atlas15 o53 (consOK (r:=⟨b16,p54⟩) atlas16 o54 (consOK (r:=⟨b17,p55⟩) atlas17 o55 nilOK))))) (by decide +kernel)
def row54_0 : List Row := [⟨b03,p52⟩,⟨b04,p53⟩,⟨b05,p54⟩,⟨b06,p55⟩,⟨b07,p56⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check54_0 : Done 3113510400 310 13 54 0 :=
  finish (rs:=row54_0) (by decide) (by decide) (consOK (r:=⟨b03,p52⟩) atlas03 o52 (consOK (r:=⟨b04,p53⟩) atlas04 o53 (consOK (r:=⟨b05,p54⟩) atlas05 o54 (consOK (r:=⟨b06,p55⟩) atlas06 o55 (consOK (r:=⟨b07,p56⟩) atlas07 o56 nilOK))))) (by decide +kernel)
def row54_1 : List Row := [⟨b13,p52⟩,⟨b14,p53⟩,⟨b15,p54⟩,⟨b16,p55⟩,⟨b17,p56⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check54_1 : Done 3113510400 310 13 54 1 :=
  finish (rs:=row54_1) (by decide) (by decide) (consOK (r:=⟨b13,p52⟩) atlas13 o52 (consOK (r:=⟨b14,p53⟩) atlas14 o53 (consOK (r:=⟨b15,p54⟩) atlas15 o54 (consOK (r:=⟨b16,p55⟩) atlas16 o55 (consOK (r:=⟨b17,p56⟩) atlas17 o56 nilOK))))) (by decide +kernel)
def row55_0 : List Row := [⟨b03,p53⟩,⟨b04,p54⟩,⟨b05,p55⟩,⟨b06,p56⟩,⟨b07,p57⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check55_0 : Done 3113510400 310 13 55 0 :=
  finish (rs:=row55_0) (by decide) (by decide) (consOK (r:=⟨b03,p53⟩) atlas03 o53 (consOK (r:=⟨b04,p54⟩) atlas04 o54 (consOK (r:=⟨b05,p55⟩) atlas05 o55 (consOK (r:=⟨b06,p56⟩) atlas06 o56 (consOK (r:=⟨b07,p57⟩) atlas07 o57 nilOK))))) (by decide +kernel)
def row55_1 : List Row := [⟨b13,p53⟩,⟨b14,p54⟩,⟨b15,p55⟩,⟨b16,p56⟩,⟨b17,p57⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check55_1 : Done 3113510400 310 13 55 1 :=
  finish (rs:=row55_1) (by decide) (by decide) (consOK (r:=⟨b13,p53⟩) atlas13 o53 (consOK (r:=⟨b14,p54⟩) atlas14 o54 (consOK (r:=⟨b15,p55⟩) atlas15 o55 (consOK (r:=⟨b16,p56⟩) atlas16 o56 (consOK (r:=⟨b17,p57⟩) atlas17 o57 nilOK))))) (by decide +kernel)
def row56_0 : List Row := [⟨b03,p54⟩,⟨b04,p55⟩,⟨b05,p56⟩,⟨b06,p57⟩,⟨b07,p58⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check56_0 : Done 3113510400 310 13 56 0 :=
  finish (rs:=row56_0) (by decide) (by decide) (consOK (r:=⟨b03,p54⟩) atlas03 o54 (consOK (r:=⟨b04,p55⟩) atlas04 o55 (consOK (r:=⟨b05,p56⟩) atlas05 o56 (consOK (r:=⟨b06,p57⟩) atlas06 o57 (consOK (r:=⟨b07,p58⟩) atlas07 o58 nilOK))))) (by decide +kernel)
def row56_1 : List Row := [⟨b13,p54⟩,⟨b14,p55⟩,⟨b15,p56⟩,⟨b16,p57⟩,⟨b17,p58⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check56_1 : Done 3113510400 310 13 56 1 :=
  finish (rs:=row56_1) (by decide) (by decide) (consOK (r:=⟨b13,p54⟩) atlas13 o54 (consOK (r:=⟨b14,p55⟩) atlas14 o55 (consOK (r:=⟨b15,p56⟩) atlas15 o56 (consOK (r:=⟨b16,p57⟩) atlas16 o57 (consOK (r:=⟨b17,p58⟩) atlas17 o58 nilOK))))) (by decide +kernel)
def row57_0 : List Row := [⟨b03,p55⟩,⟨b04,p56⟩,⟨b05,p57⟩,⟨b06,p58⟩,⟨b07,p59⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check57_0 : Done 3113510400 310 13 57 0 :=
  finish (rs:=row57_0) (by decide) (by decide) (consOK (r:=⟨b03,p55⟩) atlas03 o55 (consOK (r:=⟨b04,p56⟩) atlas04 o56 (consOK (r:=⟨b05,p57⟩) atlas05 o57 (consOK (r:=⟨b06,p58⟩) atlas06 o58 (consOK (r:=⟨b07,p59⟩) atlas07 o59 nilOK))))) (by decide +kernel)
def row57_1 : List Row := [⟨b13,p55⟩,⟨b14,p56⟩,⟨b15,p57⟩,⟨b16,p58⟩,⟨b17,p59⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check57_1 : Done 3113510400 310 13 57 1 :=
  finish (rs:=row57_1) (by decide) (by decide) (consOK (r:=⟨b13,p55⟩) atlas13 o55 (consOK (r:=⟨b14,p56⟩) atlas14 o56 (consOK (r:=⟨b15,p57⟩) atlas15 o57 (consOK (r:=⟨b16,p58⟩) atlas16 o58 (consOK (r:=⟨b17,p59⟩) atlas17 o59 nilOK))))) (by decide +kernel)
def row58_0 : List Row := [⟨b03,p56⟩,⟨b04,p57⟩,⟨b05,p58⟩,⟨b06,p59⟩,⟨b07,p60⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check58_0 : Done 3113510400 310 13 58 0 :=
  finish (rs:=row58_0) (by decide) (by decide) (consOK (r:=⟨b03,p56⟩) atlas03 o56 (consOK (r:=⟨b04,p57⟩) atlas04 o57 (consOK (r:=⟨b05,p58⟩) atlas05 o58 (consOK (r:=⟨b06,p59⟩) atlas06 o59 (consOK (r:=⟨b07,p60⟩) atlas07 o60 nilOK))))) (by decide +kernel)
def row58_1 : List Row := [⟨b13,p56⟩,⟨b14,p57⟩,⟨b15,p58⟩,⟨b16,p59⟩,⟨b17,p60⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check58_1 : Done 3113510400 310 13 58 1 :=
  finish (rs:=row58_1) (by decide) (by decide) (consOK (r:=⟨b13,p56⟩) atlas13 o56 (consOK (r:=⟨b14,p57⟩) atlas14 o57 (consOK (r:=⟨b15,p58⟩) atlas15 o58 (consOK (r:=⟨b16,p59⟩) atlas16 o59 (consOK (r:=⟨b17,p60⟩) atlas17 o60 nilOK))))) (by decide +kernel)
def row59_0 : List Row := [⟨b03,p57⟩,⟨b04,p58⟩,⟨b05,p59⟩,⟨b06,p60⟩,⟨b07,p61⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check59_0 : Done 3113510400 310 13 59 0 :=
  finish (rs:=row59_0) (by decide) (by decide) (consOK (r:=⟨b03,p57⟩) atlas03 o57 (consOK (r:=⟨b04,p58⟩) atlas04 o58 (consOK (r:=⟨b05,p59⟩) atlas05 o59 (consOK (r:=⟨b06,p60⟩) atlas06 o60 (consOK (r:=⟨b07,p61⟩) atlas07 o61 nilOK))))) (by decide +kernel)
def row59_1 : List Row := [⟨b13,p57⟩,⟨b14,p58⟩,⟨b15,p59⟩,⟨b16,p60⟩,⟨b17,p61⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check59_1 : Done 3113510400 310 13 59 1 :=
  finish (rs:=row59_1) (by decide) (by decide) (consOK (r:=⟨b13,p57⟩) atlas13 o57 (consOK (r:=⟨b14,p58⟩) atlas14 o58 (consOK (r:=⟨b15,p59⟩) atlas15 o59 (consOK (r:=⟨b16,p60⟩) atlas16 o60 (consOK (r:=⟨b17,p61⟩) atlas17 o61 nilOK))))) (by decide +kernel)
def row60_0 : List Row := [⟨b03,p58⟩,⟨b04,p59⟩,⟨b05,p60⟩,⟨b06,p61⟩,⟨b07,p62⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check60_0 : Done 3113510400 310 13 60 0 :=
  finish (rs:=row60_0) (by decide) (by decide) (consOK (r:=⟨b03,p58⟩) atlas03 o58 (consOK (r:=⟨b04,p59⟩) atlas04 o59 (consOK (r:=⟨b05,p60⟩) atlas05 o60 (consOK (r:=⟨b06,p61⟩) atlas06 o61 (consOK (r:=⟨b07,p62⟩) atlas07 o62 nilOK))))) (by decide +kernel)
def row60_1 : List Row := [⟨b13,p58⟩,⟨b14,p59⟩,⟨b15,p60⟩,⟨b16,p61⟩,⟨b17,p62⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check60_1 : Done 3113510400 310 13 60 1 :=
  finish (rs:=row60_1) (by decide) (by decide) (consOK (r:=⟨b13,p58⟩) atlas13 o58 (consOK (r:=⟨b14,p59⟩) atlas14 o59 (consOK (r:=⟨b15,p60⟩) atlas15 o60 (consOK (r:=⟨b16,p61⟩) atlas16 o61 (consOK (r:=⟨b17,p62⟩) atlas17 o62 nilOK))))) (by decide +kernel)
def row61_0 : List Row := [⟨b03,p59⟩,⟨b04,p60⟩,⟨b05,p61⟩,⟨b06,p62⟩,⟨b07,p63⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check61_0 : Done 3113510400 310 13 61 0 :=
  finish (rs:=row61_0) (by decide) (by decide) (consOK (r:=⟨b03,p59⟩) atlas03 o59 (consOK (r:=⟨b04,p60⟩) atlas04 o60 (consOK (r:=⟨b05,p61⟩) atlas05 o61 (consOK (r:=⟨b06,p62⟩) atlas06 o62 (consOK (r:=⟨b07,p63⟩) atlas07 o63 nilOK))))) (by decide +kernel)
def row61_1 : List Row := [⟨b13,p59⟩,⟨b14,p60⟩,⟨b15,p61⟩,⟨b16,p62⟩,⟨b17,p63⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check61_1 : Done 3113510400 310 13 61 1 :=
  finish (rs:=row61_1) (by decide) (by decide) (consOK (r:=⟨b13,p59⟩) atlas13 o59 (consOK (r:=⟨b14,p60⟩) atlas14 o60 (consOK (r:=⟨b15,p61⟩) atlas15 o61 (consOK (r:=⟨b16,p62⟩) atlas16 o62 (consOK (r:=⟨b17,p63⟩) atlas17 o63 nilOK))))) (by decide +kernel)
def row62_0 : List Row := [⟨b03,p60⟩,⟨b04,p61⟩,⟨b05,p62⟩,⟨b06,p63⟩,⟨b07,p64⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check62_0 : Done 3113510400 310 13 62 0 :=
  finish (rs:=row62_0) (by decide) (by decide) (consOK (r:=⟨b03,p60⟩) atlas03 o60 (consOK (r:=⟨b04,p61⟩) atlas04 o61 (consOK (r:=⟨b05,p62⟩) atlas05 o62 (consOK (r:=⟨b06,p63⟩) atlas06 o63 (consOK (r:=⟨b07,p64⟩) atlas07 o64 nilOK))))) (by decide +kernel)
def row62_1 : List Row := [⟨b13,p60⟩,⟨b14,p61⟩,⟨b15,p62⟩,⟨b16,p63⟩,⟨b17,p64⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check62_1 : Done 3113510400 310 13 62 1 :=
  finish (rs:=row62_1) (by decide) (by decide) (consOK (r:=⟨b13,p60⟩) atlas13 o60 (consOK (r:=⟨b14,p61⟩) atlas14 o61 (consOK (r:=⟨b15,p62⟩) atlas15 o62 (consOK (r:=⟨b16,p63⟩) atlas16 o63 (consOK (r:=⟨b17,p64⟩) atlas17 o64 nilOK))))) (by decide +kernel)
def row63_0 : List Row := [⟨b03,p61⟩,⟨b04,p62⟩,⟨b05,p63⟩,⟨b06,p64⟩,⟨b07,p65⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check63_0 : Done 3113510400 310 13 63 0 :=
  finish (rs:=row63_0) (by decide) (by decide) (consOK (r:=⟨b03,p61⟩) atlas03 o61 (consOK (r:=⟨b04,p62⟩) atlas04 o62 (consOK (r:=⟨b05,p63⟩) atlas05 o63 (consOK (r:=⟨b06,p64⟩) atlas06 o64 (consOK (r:=⟨b07,p65⟩) atlas07 o65 nilOK))))) (by decide +kernel)
def row63_1 : List Row := [⟨b13,p61⟩,⟨b14,p62⟩,⟨b15,p63⟩,⟨b16,p64⟩,⟨b17,p65⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check63_1 : Done 3113510400 310 13 63 1 :=
  finish (rs:=row63_1) (by decide) (by decide) (consOK (r:=⟨b13,p61⟩) atlas13 o61 (consOK (r:=⟨b14,p62⟩) atlas14 o62 (consOK (r:=⟨b15,p63⟩) atlas15 o63 (consOK (r:=⟨b16,p64⟩) atlas16 o64 (consOK (r:=⟨b17,p65⟩) atlas17 o65 nilOK))))) (by decide +kernel)
def row64_0 : List Row := [⟨b03,p62⟩,⟨b04,p63⟩,⟨b05,p64⟩,⟨b06,p65⟩,⟨b07,p66⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check64_0 : Done 3113510400 310 13 64 0 :=
  finish (rs:=row64_0) (by decide) (by decide) (consOK (r:=⟨b03,p62⟩) atlas03 o62 (consOK (r:=⟨b04,p63⟩) atlas04 o63 (consOK (r:=⟨b05,p64⟩) atlas05 o64 (consOK (r:=⟨b06,p65⟩) atlas06 o65 (consOK (r:=⟨b07,p66⟩) atlas07 o66 nilOK))))) (by decide +kernel)
def row64_1 : List Row := [⟨b13,p62⟩,⟨b14,p63⟩,⟨b15,p64⟩,⟨b16,p65⟩,⟨b17,p66⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check64_1 : Done 3113510400 310 13 64 1 :=
  finish (rs:=row64_1) (by decide) (by decide) (consOK (r:=⟨b13,p62⟩) atlas13 o62 (consOK (r:=⟨b14,p63⟩) atlas14 o63 (consOK (r:=⟨b15,p64⟩) atlas15 o64 (consOK (r:=⟨b16,p65⟩) atlas16 o65 (consOK (r:=⟨b17,p66⟩) atlas17 o66 nilOK))))) (by decide +kernel)
def row65_0 : List Row := [⟨b03,p63⟩,⟨b04,p64⟩,⟨b05,p65⟩,⟨b06,p66⟩,⟨b07,p67⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check65_0 : Done 3113510400 310 13 65 0 :=
  finish (rs:=row65_0) (by decide) (by decide) (consOK (r:=⟨b03,p63⟩) atlas03 o63 (consOK (r:=⟨b04,p64⟩) atlas04 o64 (consOK (r:=⟨b05,p65⟩) atlas05 o65 (consOK (r:=⟨b06,p66⟩) atlas06 o66 (consOK (r:=⟨b07,p67⟩) atlas07 o67 nilOK))))) (by decide +kernel)
def row65_1 : List Row := [⟨b13,p63⟩,⟨b14,p64⟩,⟨b15,p65⟩,⟨b16,p66⟩,⟨b17,p67⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check65_1 : Done 3113510400 310 13 65 1 :=
  finish (rs:=row65_1) (by decide) (by decide) (consOK (r:=⟨b13,p63⟩) atlas13 o63 (consOK (r:=⟨b14,p64⟩) atlas14 o64 (consOK (r:=⟨b15,p65⟩) atlas15 o65 (consOK (r:=⟨b16,p66⟩) atlas16 o66 (consOK (r:=⟨b17,p67⟩) atlas17 o67 nilOK))))) (by decide +kernel)
def row66_0 : List Row := [⟨b03,p64⟩,⟨b04,p65⟩,⟨b05,p66⟩,⟨b06,p67⟩,⟨b07,p68⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check66_0 : Done 3113510400 310 13 66 0 :=
  finish (rs:=row66_0) (by decide) (by decide) (consOK (r:=⟨b03,p64⟩) atlas03 o64 (consOK (r:=⟨b04,p65⟩) atlas04 o65 (consOK (r:=⟨b05,p66⟩) atlas05 o66 (consOK (r:=⟨b06,p67⟩) atlas06 o67 (consOK (r:=⟨b07,p68⟩) atlas07 o68 nilOK))))) (by decide +kernel)
def row66_1 : List Row := [⟨b13,p64⟩,⟨b14,p65⟩,⟨b15,p66⟩,⟨b16,p67⟩,⟨b17,p68⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check66_1 : Done 3113510400 310 13 66 1 :=
  finish (rs:=row66_1) (by decide) (by decide) (consOK (r:=⟨b13,p64⟩) atlas13 o64 (consOK (r:=⟨b14,p65⟩) atlas14 o65 (consOK (r:=⟨b15,p66⟩) atlas15 o66 (consOK (r:=⟨b16,p67⟩) atlas16 o67 (consOK (r:=⟨b17,p68⟩) atlas17 o68 nilOK))))) (by decide +kernel)
def row67_0 : List Row := [⟨b03,p65⟩,⟨b04,p66⟩,⟨b05,p67⟩,⟨b06,p68⟩,⟨b07,p69⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check67_0 : Done 3113510400 310 13 67 0 :=
  finish (rs:=row67_0) (by decide) (by decide) (consOK (r:=⟨b03,p65⟩) atlas03 o65 (consOK (r:=⟨b04,p66⟩) atlas04 o66 (consOK (r:=⟨b05,p67⟩) atlas05 o67 (consOK (r:=⟨b06,p68⟩) atlas06 o68 (consOK (r:=⟨b07,p69⟩) atlas07 o69 nilOK))))) (by decide +kernel)
def row67_1 : List Row := [⟨b13,p65⟩,⟨b14,p66⟩,⟨b15,p67⟩,⟨b16,p68⟩,⟨b17,p69⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check67_1 : Done 3113510400 310 13 67 1 :=
  finish (rs:=row67_1) (by decide) (by decide) (consOK (r:=⟨b13,p65⟩) atlas13 o65 (consOK (r:=⟨b14,p66⟩) atlas14 o66 (consOK (r:=⟨b15,p67⟩) atlas15 o67 (consOK (r:=⟨b16,p68⟩) atlas16 o68 (consOK (r:=⟨b17,p69⟩) atlas17 o69 nilOK))))) (by decide +kernel)
def row68_0 : List Row := [⟨b03,p66⟩,⟨b04,p67⟩,⟨b05,p68⟩,⟨b06,p69⟩,⟨b07,p70⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check68_0 : Done 3113510400 310 13 68 0 :=
  finish (rs:=row68_0) (by decide) (by decide) (consOK (r:=⟨b03,p66⟩) atlas03 o66 (consOK (r:=⟨b04,p67⟩) atlas04 o67 (consOK (r:=⟨b05,p68⟩) atlas05 o68 (consOK (r:=⟨b06,p69⟩) atlas06 o69 (consOK (r:=⟨b07,p70⟩) atlas07 o70 nilOK))))) (by decide +kernel)
def row68_1 : List Row := [⟨b13,p66⟩,⟨b14,p67⟩,⟨b15,p68⟩,⟨b16,p69⟩,⟨b17,p70⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check68_1 : Done 3113510400 310 13 68 1 :=
  finish (rs:=row68_1) (by decide) (by decide) (consOK (r:=⟨b13,p66⟩) atlas13 o66 (consOK (r:=⟨b14,p67⟩) atlas14 o67 (consOK (r:=⟨b15,p68⟩) atlas15 o68 (consOK (r:=⟨b16,p69⟩) atlas16 o69 (consOK (r:=⟨b17,p70⟩) atlas17 o70 nilOK))))) (by decide +kernel)
def row69_0 : List Row := [⟨b03,p67⟩,⟨b04,p68⟩,⟨b05,p69⟩,⟨b06,p70⟩,⟨b07,p71⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check69_0 : Done 3113510400 310 13 69 0 :=
  finish (rs:=row69_0) (by decide) (by decide) (consOK (r:=⟨b03,p67⟩) atlas03 o67 (consOK (r:=⟨b04,p68⟩) atlas04 o68 (consOK (r:=⟨b05,p69⟩) atlas05 o69 (consOK (r:=⟨b06,p70⟩) atlas06 o70 (consOK (r:=⟨b07,p71⟩) atlas07 o71 nilOK))))) (by decide +kernel)
def row69_1 : List Row := [⟨b13,p67⟩,⟨b14,p68⟩,⟨b15,p69⟩,⟨b16,p70⟩,⟨b17,p71⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check69_1 : Done 3113510400 310 13 69 1 :=
  finish (rs:=row69_1) (by decide) (by decide) (consOK (r:=⟨b13,p67⟩) atlas13 o67 (consOK (r:=⟨b14,p68⟩) atlas14 o68 (consOK (r:=⟨b15,p69⟩) atlas15 o69 (consOK (r:=⟨b16,p70⟩) atlas16 o70 (consOK (r:=⟨b17,p71⟩) atlas17 o71 nilOK))))) (by decide +kernel)
def row70_0 : List Row := [⟨b03,p68⟩,⟨b04,p69⟩,⟨b05,p70⟩,⟨b06,p71⟩,⟨b07,p72⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check70_0 : Done 3113510400 310 13 70 0 :=
  finish (rs:=row70_0) (by decide) (by decide) (consOK (r:=⟨b03,p68⟩) atlas03 o68 (consOK (r:=⟨b04,p69⟩) atlas04 o69 (consOK (r:=⟨b05,p70⟩) atlas05 o70 (consOK (r:=⟨b06,p71⟩) atlas06 o71 (consOK (r:=⟨b07,p72⟩) atlas07 o72 nilOK))))) (by decide +kernel)
def row70_1 : List Row := [⟨b13,p68⟩,⟨b14,p69⟩,⟨b15,p70⟩,⟨b16,p71⟩,⟨b17,p72⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check70_1 : Done 3113510400 310 13 70 1 :=
  finish (rs:=row70_1) (by decide) (by decide) (consOK (r:=⟨b13,p68⟩) atlas13 o68 (consOK (r:=⟨b14,p69⟩) atlas14 o69 (consOK (r:=⟨b15,p70⟩) atlas15 o70 (consOK (r:=⟨b16,p71⟩) atlas16 o71 (consOK (r:=⟨b17,p72⟩) atlas17 o72 nilOK))))) (by decide +kernel)
def row71_0 : List Row := [⟨b03,p69⟩,⟨b04,p70⟩,⟨b05,p71⟩,⟨b06,p72⟩,⟨b07,p73⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check71_0 : Done 3113510400 310 13 71 0 :=
  finish (rs:=row71_0) (by decide) (by decide) (consOK (r:=⟨b03,p69⟩) atlas03 o69 (consOK (r:=⟨b04,p70⟩) atlas04 o70 (consOK (r:=⟨b05,p71⟩) atlas05 o71 (consOK (r:=⟨b06,p72⟩) atlas06 o72 (consOK (r:=⟨b07,p73⟩) atlas07 o73 nilOK))))) (by decide +kernel)
def row71_1 : List Row := [⟨b13,p69⟩,⟨b14,p70⟩,⟨b15,p71⟩,⟨b16,p72⟩,⟨b17,p73⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check71_1 : Done 3113510400 310 13 71 1 :=
  finish (rs:=row71_1) (by decide) (by decide) (consOK (r:=⟨b13,p69⟩) atlas13 o69 (consOK (r:=⟨b14,p70⟩) atlas14 o70 (consOK (r:=⟨b15,p71⟩) atlas15 o71 (consOK (r:=⟨b16,p72⟩) atlas16 o72 (consOK (r:=⟨b17,p73⟩) atlas17 o73 nilOK))))) (by decide +kernel)
def row72_0 : List Row := [⟨b03,p70⟩,⟨b04,p71⟩,⟨b05,p72⟩,⟨b06,p73⟩,⟨b07,p74⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check72_0 : Done 3113510400 310 13 72 0 :=
  finish (rs:=row72_0) (by decide) (by decide) (consOK (r:=⟨b03,p70⟩) atlas03 o70 (consOK (r:=⟨b04,p71⟩) atlas04 o71 (consOK (r:=⟨b05,p72⟩) atlas05 o72 (consOK (r:=⟨b06,p73⟩) atlas06 o73 (consOK (r:=⟨b07,p74⟩) atlas07 o74 nilOK))))) (by decide +kernel)
def row72_1 : List Row := [⟨b13,p70⟩,⟨b14,p71⟩,⟨b15,p72⟩,⟨b16,p73⟩,⟨b17,p74⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check72_1 : Done 3113510400 310 13 72 1 :=
  finish (rs:=row72_1) (by decide) (by decide) (consOK (r:=⟨b13,p70⟩) atlas13 o70 (consOK (r:=⟨b14,p71⟩) atlas14 o71 (consOK (r:=⟨b15,p72⟩) atlas15 o72 (consOK (r:=⟨b16,p73⟩) atlas16 o73 (consOK (r:=⟨b17,p74⟩) atlas17 o74 nilOK))))) (by decide +kernel)
def row73_0 : List Row := [⟨b03,p71⟩,⟨b04,p72⟩,⟨b05,p73⟩,⟨b06,p74⟩,⟨b07,p75⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check73_0 : Done 3113510400 310 13 73 0 :=
  finish (rs:=row73_0) (by decide) (by decide) (consOK (r:=⟨b03,p71⟩) atlas03 o71 (consOK (r:=⟨b04,p72⟩) atlas04 o72 (consOK (r:=⟨b05,p73⟩) atlas05 o73 (consOK (r:=⟨b06,p74⟩) atlas06 o74 (consOK (r:=⟨b07,p75⟩) atlas07 o75 nilOK))))) (by decide +kernel)
def row73_1 : List Row := [⟨b13,p71⟩,⟨b14,p72⟩,⟨b15,p73⟩,⟨b16,p74⟩,⟨b17,p75⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check73_1 : Done 3113510400 310 13 73 1 :=
  finish (rs:=row73_1) (by decide) (by decide) (consOK (r:=⟨b13,p71⟩) atlas13 o71 (consOK (r:=⟨b14,p72⟩) atlas14 o72 (consOK (r:=⟨b15,p73⟩) atlas15 o73 (consOK (r:=⟨b16,p74⟩) atlas16 o74 (consOK (r:=⟨b17,p75⟩) atlas17 o75 nilOK))))) (by decide +kernel)
def row74_0 : List Row := [⟨b03,p72⟩,⟨b04,p73⟩,⟨b05,p74⟩,⟨b06,p75⟩,⟨b07,p76⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check74_0 : Done 3113510400 310 13 74 0 :=
  finish (rs:=row74_0) (by decide) (by decide) (consOK (r:=⟨b03,p72⟩) atlas03 o72 (consOK (r:=⟨b04,p73⟩) atlas04 o73 (consOK (r:=⟨b05,p74⟩) atlas05 o74 (consOK (r:=⟨b06,p75⟩) atlas06 o75 (consOK (r:=⟨b07,p76⟩) atlas07 o76 nilOK))))) (by decide +kernel)
def row74_1 : List Row := [⟨b13,p72⟩,⟨b14,p73⟩,⟨b15,p74⟩,⟨b16,p75⟩,⟨b17,p76⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check74_1 : Done 3113510400 310 13 74 1 :=
  finish (rs:=row74_1) (by decide) (by decide) (consOK (r:=⟨b13,p72⟩) atlas13 o72 (consOK (r:=⟨b14,p73⟩) atlas14 o73 (consOK (r:=⟨b15,p74⟩) atlas15 o74 (consOK (r:=⟨b16,p75⟩) atlas16 o75 (consOK (r:=⟨b17,p76⟩) atlas17 o76 nilOK))))) (by decide +kernel)
def row75_0 : List Row := [⟨b03,p73⟩,⟨b04,p74⟩,⟨b05,p75⟩,⟨b06,p76⟩,⟨b07,p77⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check75_0 : Done 3113510400 310 13 75 0 :=
  finish (rs:=row75_0) (by decide) (by decide) (consOK (r:=⟨b03,p73⟩) atlas03 o73 (consOK (r:=⟨b04,p74⟩) atlas04 o74 (consOK (r:=⟨b05,p75⟩) atlas05 o75 (consOK (r:=⟨b06,p76⟩) atlas06 o76 (consOK (r:=⟨b07,p77⟩) atlas07 o77 nilOK))))) (by decide +kernel)
def row75_1 : List Row := [⟨b13,p73⟩,⟨b14,p74⟩,⟨b15,p75⟩,⟨b16,p76⟩,⟨b17,p77⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check75_1 : Done 3113510400 310 13 75 1 :=
  finish (rs:=row75_1) (by decide) (by decide) (consOK (r:=⟨b13,p73⟩) atlas13 o73 (consOK (r:=⟨b14,p74⟩) atlas14 o74 (consOK (r:=⟨b15,p75⟩) atlas15 o75 (consOK (r:=⟨b16,p76⟩) atlas16 o76 (consOK (r:=⟨b17,p77⟩) atlas17 o77 nilOK))))) (by decide +kernel)
def row76_0 : List Row := [⟨b03,p74⟩,⟨b04,p75⟩,⟨b05,p76⟩,⟨b06,p77⟩,⟨b07,p78⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check76_0 : Done 3113510400 310 13 76 0 :=
  finish (rs:=row76_0) (by decide) (by decide) (consOK (r:=⟨b03,p74⟩) atlas03 o74 (consOK (r:=⟨b04,p75⟩) atlas04 o75 (consOK (r:=⟨b05,p76⟩) atlas05 o76 (consOK (r:=⟨b06,p77⟩) atlas06 o77 (consOK (r:=⟨b07,p78⟩) atlas07 o78 nilOK))))) (by decide +kernel)
def row76_1 : List Row := [⟨b13,p74⟩,⟨b14,p75⟩,⟨b15,p76⟩,⟨b16,p77⟩,⟨b17,p78⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check76_1 : Done 3113510400 310 13 76 1 :=
  finish (rs:=row76_1) (by decide) (by decide) (consOK (r:=⟨b13,p74⟩) atlas13 o74 (consOK (r:=⟨b14,p75⟩) atlas14 o75 (consOK (r:=⟨b15,p76⟩) atlas15 o76 (consOK (r:=⟨b16,p77⟩) atlas16 o77 (consOK (r:=⟨b17,p78⟩) atlas17 o78 nilOK))))) (by decide +kernel)
def row77_0 : List Row := [⟨b03,p75⟩,⟨b04,p76⟩,⟨b05,p77⟩,⟨b06,p78⟩,⟨b07,p79⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check77_0 : Done 3113510400 310 13 77 0 :=
  finish (rs:=row77_0) (by decide) (by decide) (consOK (r:=⟨b03,p75⟩) atlas03 o75 (consOK (r:=⟨b04,p76⟩) atlas04 o76 (consOK (r:=⟨b05,p77⟩) atlas05 o77 (consOK (r:=⟨b06,p78⟩) atlas06 o78 (consOK (r:=⟨b07,p79⟩) atlas07 o79 nilOK))))) (by decide +kernel)
def row77_1 : List Row := [⟨b13,p75⟩,⟨b14,p76⟩,⟨b15,p77⟩,⟨b16,p78⟩,⟨b17,p79⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check77_1 : Done 3113510400 310 13 77 1 :=
  finish (rs:=row77_1) (by decide) (by decide) (consOK (r:=⟨b13,p75⟩) atlas13 o75 (consOK (r:=⟨b14,p76⟩) atlas14 o76 (consOK (r:=⟨b15,p77⟩) atlas15 o77 (consOK (r:=⟨b16,p78⟩) atlas16 o78 (consOK (r:=⟨b17,p79⟩) atlas17 o79 nilOK))))) (by decide +kernel)
def row78_0 : List Row := [⟨b03,p76⟩,⟨b04,p77⟩,⟨b05,p78⟩,⟨b06,p79⟩,⟨b07,p80⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check78_0 : Done 3113510400 310 13 78 0 :=
  finish (rs:=row78_0) (by decide) (by decide) (consOK (r:=⟨b03,p76⟩) atlas03 o76 (consOK (r:=⟨b04,p77⟩) atlas04 o77 (consOK (r:=⟨b05,p78⟩) atlas05 o78 (consOK (r:=⟨b06,p79⟩) atlas06 o79 (consOK (r:=⟨b07,p80⟩) atlas07 o80 nilOK))))) (by decide +kernel)
def row78_1 : List Row := [⟨b13,p76⟩,⟨b14,p77⟩,⟨b15,p78⟩,⟨b16,p79⟩,⟨b17,p80⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check78_1 : Done 3113510400 310 13 78 1 :=
  finish (rs:=row78_1) (by decide) (by decide) (consOK (r:=⟨b13,p76⟩) atlas13 o76 (consOK (r:=⟨b14,p77⟩) atlas14 o77 (consOK (r:=⟨b15,p78⟩) atlas15 o78 (consOK (r:=⟨b16,p79⟩) atlas16 o79 (consOK (r:=⟨b17,p80⟩) atlas17 o80 nilOK))))) (by decide +kernel)
def row79_0 : List Row := [⟨b03,p77⟩,⟨b04,p78⟩,⟨b05,p79⟩,⟨b06,p80⟩,⟨b07,p81⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check79_0 : Done 3113510400 310 13 79 0 :=
  finish (rs:=row79_0) (by decide) (by decide) (consOK (r:=⟨b03,p77⟩) atlas03 o77 (consOK (r:=⟨b04,p78⟩) atlas04 o78 (consOK (r:=⟨b05,p79⟩) atlas05 o79 (consOK (r:=⟨b06,p80⟩) atlas06 o80 (consOK (r:=⟨b07,p81⟩) atlas07 o81 nilOK))))) (by decide +kernel)
def row79_1 : List Row := [⟨b13,p77⟩,⟨b14,p78⟩,⟨b15,p79⟩,⟨b16,p80⟩,⟨b17,p81⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check79_1 : Done 3113510400 310 13 79 1 :=
  finish (rs:=row79_1) (by decide) (by decide) (consOK (r:=⟨b13,p77⟩) atlas13 o77 (consOK (r:=⟨b14,p78⟩) atlas14 o78 (consOK (r:=⟨b15,p79⟩) atlas15 o79 (consOK (r:=⟨b16,p80⟩) atlas16 o80 (consOK (r:=⟨b17,p81⟩) atlas17 o81 nilOK))))) (by decide +kernel)
def row80_0 : List Row := [⟨b03,p78⟩,⟨b04,p79⟩,⟨b05,p80⟩,⟨b06,p81⟩,⟨b07,p82⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check80_0 : Done 3113510400 310 13 80 0 :=
  finish (rs:=row80_0) (by decide) (by decide) (consOK (r:=⟨b03,p78⟩) atlas03 o78 (consOK (r:=⟨b04,p79⟩) atlas04 o79 (consOK (r:=⟨b05,p80⟩) atlas05 o80 (consOK (r:=⟨b06,p81⟩) atlas06 o81 (consOK (r:=⟨b07,p82⟩) atlas07 o82 nilOK))))) (by decide +kernel)
def row80_1 : List Row := [⟨b13,p78⟩,⟨b14,p79⟩,⟨b15,p80⟩,⟨b16,p81⟩,⟨b17,p82⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check80_1 : Done 3113510400 310 13 80 1 :=
  finish (rs:=row80_1) (by decide) (by decide) (consOK (r:=⟨b13,p78⟩) atlas13 o78 (consOK (r:=⟨b14,p79⟩) atlas14 o79 (consOK (r:=⟨b15,p80⟩) atlas15 o80 (consOK (r:=⟨b16,p81⟩) atlas16 o81 (consOK (r:=⟨b17,p82⟩) atlas17 o82 nilOK))))) (by decide +kernel)
def row81_0 : List Row := [⟨b03,p79⟩,⟨b04,p80⟩,⟨b05,p81⟩,⟨b06,p82⟩,⟨b07,p83⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check81_0 : Done 3113510400 310 13 81 0 :=
  finish (rs:=row81_0) (by decide) (by decide) (consOK (r:=⟨b03,p79⟩) atlas03 o79 (consOK (r:=⟨b04,p80⟩) atlas04 o80 (consOK (r:=⟨b05,p81⟩) atlas05 o81 (consOK (r:=⟨b06,p82⟩) atlas06 o82 (consOK (r:=⟨b07,p83⟩) atlas07 o83 nilOK))))) (by decide +kernel)
def row81_1 : List Row := [⟨b13,p79⟩,⟨b14,p80⟩,⟨b15,p81⟩,⟨b16,p82⟩,⟨b17,p83⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check81_1 : Done 3113510400 310 13 81 1 :=
  finish (rs:=row81_1) (by decide) (by decide) (consOK (r:=⟨b13,p79⟩) atlas13 o79 (consOK (r:=⟨b14,p80⟩) atlas14 o80 (consOK (r:=⟨b15,p81⟩) atlas15 o81 (consOK (r:=⟨b16,p82⟩) atlas16 o82 (consOK (r:=⟨b17,p83⟩) atlas17 o83 nilOK))))) (by decide +kernel)
def row82_0 : List Row := [⟨b03,p80⟩,⟨b04,p81⟩,⟨b05,p82⟩,⟨b06,p83⟩,⟨b07,p84⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check82_0 : Done 3113510400 310 13 82 0 :=
  finish (rs:=row82_0) (by decide) (by decide) (consOK (r:=⟨b03,p80⟩) atlas03 o80 (consOK (r:=⟨b04,p81⟩) atlas04 o81 (consOK (r:=⟨b05,p82⟩) atlas05 o82 (consOK (r:=⟨b06,p83⟩) atlas06 o83 (consOK (r:=⟨b07,p84⟩) atlas07 o84 nilOK))))) (by decide +kernel)
def row82_1 : List Row := [⟨b13,p80⟩,⟨b14,p81⟩,⟨b15,p82⟩,⟨b16,p83⟩,⟨b17,p84⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check82_1 : Done 3113510400 310 13 82 1 :=
  finish (rs:=row82_1) (by decide) (by decide) (consOK (r:=⟨b13,p80⟩) atlas13 o80 (consOK (r:=⟨b14,p81⟩) atlas14 o81 (consOK (r:=⟨b15,p82⟩) atlas15 o82 (consOK (r:=⟨b16,p83⟩) atlas16 o83 (consOK (r:=⟨b17,p84⟩) atlas17 o84 nilOK))))) (by decide +kernel)
def row83_0 : List Row := [⟨b03,p81⟩,⟨b04,p82⟩,⟨b05,p83⟩,⟨b06,p84⟩,⟨b07,p85⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check83_0 : Done 3113510400 310 13 83 0 :=
  finish (rs:=row83_0) (by decide) (by decide) (consOK (r:=⟨b03,p81⟩) atlas03 o81 (consOK (r:=⟨b04,p82⟩) atlas04 o82 (consOK (r:=⟨b05,p83⟩) atlas05 o83 (consOK (r:=⟨b06,p84⟩) atlas06 o84 (consOK (r:=⟨b07,p85⟩) atlas07 o85 nilOK))))) (by decide +kernel)
def row83_1 : List Row := [⟨b13,p81⟩,⟨b14,p82⟩,⟨b15,p83⟩,⟨b16,p84⟩,⟨b17,p85⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check83_1 : Done 3113510400 310 13 83 1 :=
  finish (rs:=row83_1) (by decide) (by decide) (consOK (r:=⟨b13,p81⟩) atlas13 o81 (consOK (r:=⟨b14,p82⟩) atlas14 o82 (consOK (r:=⟨b15,p83⟩) atlas15 o83 (consOK (r:=⟨b16,p84⟩) atlas16 o84 (consOK (r:=⟨b17,p85⟩) atlas17 o85 nilOK))))) (by decide +kernel)
def row84_0 : List Row := [⟨b03,p82⟩,⟨b04,p83⟩,⟨b05,p84⟩,⟨b06,p85⟩,⟨b07,p86⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check84_0 : Done 3113510400 310 13 84 0 :=
  finish (rs:=row84_0) (by decide) (by decide) (consOK (r:=⟨b03,p82⟩) atlas03 o82 (consOK (r:=⟨b04,p83⟩) atlas04 o83 (consOK (r:=⟨b05,p84⟩) atlas05 o84 (consOK (r:=⟨b06,p85⟩) atlas06 o85 (consOK (r:=⟨b07,p86⟩) atlas07 o86 nilOK))))) (by decide +kernel)
def row84_1 : List Row := [⟨b13,p82⟩,⟨b14,p83⟩,⟨b15,p84⟩,⟨b16,p85⟩,⟨b17,p86⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check84_1 : Done 3113510400 310 13 84 1 :=
  finish (rs:=row84_1) (by decide) (by decide) (consOK (r:=⟨b13,p82⟩) atlas13 o82 (consOK (r:=⟨b14,p83⟩) atlas14 o83 (consOK (r:=⟨b15,p84⟩) atlas15 o84 (consOK (r:=⟨b16,p85⟩) atlas16 o85 (consOK (r:=⟨b17,p86⟩) atlas17 o86 nilOK))))) (by decide +kernel)
def row85_0 : List Row := [⟨b03,p83⟩,⟨b04,p84⟩,⟨b05,p85⟩,⟨b06,p86⟩,⟨b07,p87⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check85_0 : Done 3113510400 310 13 85 0 :=
  finish (rs:=row85_0) (by decide) (by decide) (consOK (r:=⟨b03,p83⟩) atlas03 o83 (consOK (r:=⟨b04,p84⟩) atlas04 o84 (consOK (r:=⟨b05,p85⟩) atlas05 o85 (consOK (r:=⟨b06,p86⟩) atlas06 o86 (consOK (r:=⟨b07,p87⟩) atlas07 o87 nilOK))))) (by decide +kernel)
def row85_1 : List Row := [⟨b13,p83⟩,⟨b14,p84⟩,⟨b15,p85⟩,⟨b16,p86⟩,⟨b17,p87⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check85_1 : Done 3113510400 310 13 85 1 :=
  finish (rs:=row85_1) (by decide) (by decide) (consOK (r:=⟨b13,p83⟩) atlas13 o83 (consOK (r:=⟨b14,p84⟩) atlas14 o84 (consOK (r:=⟨b15,p85⟩) atlas15 o85 (consOK (r:=⟨b16,p86⟩) atlas16 o86 (consOK (r:=⟨b17,p87⟩) atlas17 o87 nilOK))))) (by decide +kernel)
def row86_0 : List Row := [⟨b03,p84⟩,⟨b04,p85⟩,⟨b05,p86⟩,⟨b06,p87⟩,⟨b07,p88⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check86_0 : Done 3113510400 310 13 86 0 :=
  finish (rs:=row86_0) (by decide) (by decide) (consOK (r:=⟨b03,p84⟩) atlas03 o84 (consOK (r:=⟨b04,p85⟩) atlas04 o85 (consOK (r:=⟨b05,p86⟩) atlas05 o86 (consOK (r:=⟨b06,p87⟩) atlas06 o87 (consOK (r:=⟨b07,p88⟩) atlas07 o88 nilOK))))) (by decide +kernel)
def row86_1 : List Row := [⟨b13,p84⟩,⟨b14,p85⟩,⟨b15,p86⟩,⟨b16,p87⟩,⟨b17,p88⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check86_1 : Done 3113510400 310 13 86 1 :=
  finish (rs:=row86_1) (by decide) (by decide) (consOK (r:=⟨b13,p84⟩) atlas13 o84 (consOK (r:=⟨b14,p85⟩) atlas14 o85 (consOK (r:=⟨b15,p86⟩) atlas15 o86 (consOK (r:=⟨b16,p87⟩) atlas16 o87 (consOK (r:=⟨b17,p88⟩) atlas17 o88 nilOK))))) (by decide +kernel)
def row87_0 : List Row := [⟨b03,p85⟩,⟨b04,p86⟩,⟨b05,p87⟩,⟨b06,p88⟩,⟨b07,p89⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check87_0 : Done 3113510400 310 13 87 0 :=
  finish (rs:=row87_0) (by decide) (by decide) (consOK (r:=⟨b03,p85⟩) atlas03 o85 (consOK (r:=⟨b04,p86⟩) atlas04 o86 (consOK (r:=⟨b05,p87⟩) atlas05 o87 (consOK (r:=⟨b06,p88⟩) atlas06 o88 (consOK (r:=⟨b07,p89⟩) atlas07 o89 nilOK))))) (by decide +kernel)
def row87_1 : List Row := [⟨b13,p85⟩,⟨b14,p86⟩,⟨b15,p87⟩,⟨b16,p88⟩,⟨b17,p89⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check87_1 : Done 3113510400 310 13 87 1 :=
  finish (rs:=row87_1) (by decide) (by decide) (consOK (r:=⟨b13,p85⟩) atlas13 o85 (consOK (r:=⟨b14,p86⟩) atlas14 o86 (consOK (r:=⟨b15,p87⟩) atlas15 o87 (consOK (r:=⟨b16,p88⟩) atlas16 o88 (consOK (r:=⟨b17,p89⟩) atlas17 o89 nilOK))))) (by decide +kernel)
def row88_0 : List Row := [⟨b03,p86⟩,⟨b04,p87⟩,⟨b05,p88⟩,⟨b06,p89⟩,⟨b07,p90⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check88_0 : Done 3113510400 310 13 88 0 :=
  finish (rs:=row88_0) (by decide) (by decide) (consOK (r:=⟨b03,p86⟩) atlas03 o86 (consOK (r:=⟨b04,p87⟩) atlas04 o87 (consOK (r:=⟨b05,p88⟩) atlas05 o88 (consOK (r:=⟨b06,p89⟩) atlas06 o89 (consOK (r:=⟨b07,p90⟩) atlas07 o90 nilOK))))) (by decide +kernel)
def row88_1 : List Row := [⟨b13,p86⟩,⟨b14,p87⟩,⟨b15,p88⟩,⟨b16,p89⟩,⟨b17,p90⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check88_1 : Done 3113510400 310 13 88 1 :=
  finish (rs:=row88_1) (by decide) (by decide) (consOK (r:=⟨b13,p86⟩) atlas13 o86 (consOK (r:=⟨b14,p87⟩) atlas14 o87 (consOK (r:=⟨b15,p88⟩) atlas15 o88 (consOK (r:=⟨b16,p89⟩) atlas16 o89 (consOK (r:=⟨b17,p90⟩) atlas17 o90 nilOK))))) (by decide +kernel)
def row89_0 : List Row := [⟨b03,p87⟩,⟨b04,p88⟩,⟨b05,p89⟩,⟨b06,p90⟩,⟨b07,p91⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check89_0 : Done 3113510400 310 13 89 0 :=
  finish (rs:=row89_0) (by decide) (by decide) (consOK (r:=⟨b03,p87⟩) atlas03 o87 (consOK (r:=⟨b04,p88⟩) atlas04 o88 (consOK (r:=⟨b05,p89⟩) atlas05 o89 (consOK (r:=⟨b06,p90⟩) atlas06 o90 (consOK (r:=⟨b07,p91⟩) atlas07 o91 nilOK))))) (by decide +kernel)
def row89_1 : List Row := [⟨b13,p87⟩,⟨b14,p88⟩,⟨b15,p89⟩,⟨b16,p90⟩,⟨b17,p91⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check89_1 : Done 3113510400 310 13 89 1 :=
  finish (rs:=row89_1) (by decide) (by decide) (consOK (r:=⟨b13,p87⟩) atlas13 o87 (consOK (r:=⟨b14,p88⟩) atlas14 o88 (consOK (r:=⟨b15,p89⟩) atlas15 o89 (consOK (r:=⟨b16,p90⟩) atlas16 o90 (consOK (r:=⟨b17,p91⟩) atlas17 o91 nilOK))))) (by decide +kernel)
def row90_0 : List Row := [⟨b03,p88⟩,⟨b04,p89⟩,⟨b05,p90⟩,⟨b06,p91⟩,⟨b07,p92⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check90_0 : Done 3113510400 310 13 90 0 :=
  finish (rs:=row90_0) (by decide) (by decide) (consOK (r:=⟨b03,p88⟩) atlas03 o88 (consOK (r:=⟨b04,p89⟩) atlas04 o89 (consOK (r:=⟨b05,p90⟩) atlas05 o90 (consOK (r:=⟨b06,p91⟩) atlas06 o91 (consOK (r:=⟨b07,p92⟩) atlas07 o92 nilOK))))) (by decide +kernel)
def row90_1 : List Row := [⟨b13,p88⟩,⟨b14,p89⟩,⟨b15,p90⟩,⟨b16,p91⟩,⟨b17,p92⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check90_1 : Done 3113510400 310 13 90 1 :=
  finish (rs:=row90_1) (by decide) (by decide) (consOK (r:=⟨b13,p88⟩) atlas13 o88 (consOK (r:=⟨b14,p89⟩) atlas14 o89 (consOK (r:=⟨b15,p90⟩) atlas15 o90 (consOK (r:=⟨b16,p91⟩) atlas16 o91 (consOK (r:=⟨b17,p92⟩) atlas17 o92 nilOK))))) (by decide +kernel)
def row91_0 : List Row := [⟨b03,p89⟩,⟨b04,p90⟩,⟨b05,p91⟩,⟨b06,p92⟩,⟨b07,p93⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check91_0 : Done 3113510400 310 13 91 0 :=
  finish (rs:=row91_0) (by decide) (by decide) (consOK (r:=⟨b03,p89⟩) atlas03 o89 (consOK (r:=⟨b04,p90⟩) atlas04 o90 (consOK (r:=⟨b05,p91⟩) atlas05 o91 (consOK (r:=⟨b06,p92⟩) atlas06 o92 (consOK (r:=⟨b07,p93⟩) atlas07 o93 nilOK))))) (by decide +kernel)
def row91_1 : List Row := [⟨b13,p89⟩,⟨b14,p90⟩,⟨b15,p91⟩,⟨b16,p92⟩,⟨b17,p93⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check91_1 : Done 3113510400 310 13 91 1 :=
  finish (rs:=row91_1) (by decide) (by decide) (consOK (r:=⟨b13,p89⟩) atlas13 o89 (consOK (r:=⟨b14,p90⟩) atlas14 o90 (consOK (r:=⟨b15,p91⟩) atlas15 o91 (consOK (r:=⟨b16,p92⟩) atlas16 o92 (consOK (r:=⟨b17,p93⟩) atlas17 o93 nilOK))))) (by decide +kernel)
def row92_0 : List Row := [⟨b03,p90⟩,⟨b04,p91⟩,⟨b05,p92⟩,⟨b06,p93⟩,⟨b07,p94⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check92_0 : Done 3113510400 310 13 92 0 :=
  finish (rs:=row92_0) (by decide) (by decide) (consOK (r:=⟨b03,p90⟩) atlas03 o90 (consOK (r:=⟨b04,p91⟩) atlas04 o91 (consOK (r:=⟨b05,p92⟩) atlas05 o92 (consOK (r:=⟨b06,p93⟩) atlas06 o93 (consOK (r:=⟨b07,p94⟩) atlas07 o94 nilOK))))) (by decide +kernel)
def row92_1 : List Row := [⟨b13,p90⟩,⟨b14,p91⟩,⟨b15,p92⟩,⟨b16,p93⟩,⟨b17,p94⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check92_1 : Done 3113510400 310 13 92 1 :=
  finish (rs:=row92_1) (by decide) (by decide) (consOK (r:=⟨b13,p90⟩) atlas13 o90 (consOK (r:=⟨b14,p91⟩) atlas14 o91 (consOK (r:=⟨b15,p92⟩) atlas15 o92 (consOK (r:=⟨b16,p93⟩) atlas16 o93 (consOK (r:=⟨b17,p94⟩) atlas17 o94 nilOK))))) (by decide +kernel)
def row93_0 : List Row := [⟨b03,p91⟩,⟨b04,p92⟩,⟨b05,p93⟩,⟨b06,p94⟩,⟨b07,p95⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check93_0 : Done 3113510400 310 13 93 0 :=
  finish (rs:=row93_0) (by decide) (by decide) (consOK (r:=⟨b03,p91⟩) atlas03 o91 (consOK (r:=⟨b04,p92⟩) atlas04 o92 (consOK (r:=⟨b05,p93⟩) atlas05 o93 (consOK (r:=⟨b06,p94⟩) atlas06 o94 (consOK (r:=⟨b07,p95⟩) atlas07 o95 nilOK))))) (by decide +kernel)
def row93_1 : List Row := [⟨b13,p91⟩,⟨b14,p92⟩,⟨b15,p93⟩,⟨b16,p94⟩,⟨b17,p95⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check93_1 : Done 3113510400 310 13 93 1 :=
  finish (rs:=row93_1) (by decide) (by decide) (consOK (r:=⟨b13,p91⟩) atlas13 o91 (consOK (r:=⟨b14,p92⟩) atlas14 o92 (consOK (r:=⟨b15,p93⟩) atlas15 o93 (consOK (r:=⟨b16,p94⟩) atlas16 o94 (consOK (r:=⟨b17,p95⟩) atlas17 o95 nilOK))))) (by decide +kernel)
def row94_0 : List Row := [⟨b03,p92⟩,⟨b04,p93⟩,⟨b05,p94⟩,⟨b06,p95⟩,⟨b07,p96⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check94_0 : Done 3113510400 310 13 94 0 :=
  finish (rs:=row94_0) (by decide) (by decide) (consOK (r:=⟨b03,p92⟩) atlas03 o92 (consOK (r:=⟨b04,p93⟩) atlas04 o93 (consOK (r:=⟨b05,p94⟩) atlas05 o94 (consOK (r:=⟨b06,p95⟩) atlas06 o95 (consOK (r:=⟨b07,p96⟩) atlas07 o96 nilOK))))) (by decide +kernel)
def row94_1 : List Row := [⟨b13,p92⟩,⟨b14,p93⟩,⟨b15,p94⟩,⟨b16,p95⟩,⟨b17,p96⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check94_1 : Done 3113510400 310 13 94 1 :=
  finish (rs:=row94_1) (by decide) (by decide) (consOK (r:=⟨b13,p92⟩) atlas13 o92 (consOK (r:=⟨b14,p93⟩) atlas14 o93 (consOK (r:=⟨b15,p94⟩) atlas15 o94 (consOK (r:=⟨b16,p95⟩) atlas16 o95 (consOK (r:=⟨b17,p96⟩) atlas17 o96 nilOK))))) (by decide +kernel)
def row95_0 : List Row := [⟨b03,p93⟩,⟨b04,p94⟩,⟨b05,p95⟩,⟨b06,p96⟩,⟨b07,p97⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check95_0 : Done 3113510400 310 13 95 0 :=
  finish (rs:=row95_0) (by decide) (by decide) (consOK (r:=⟨b03,p93⟩) atlas03 o93 (consOK (r:=⟨b04,p94⟩) atlas04 o94 (consOK (r:=⟨b05,p95⟩) atlas05 o95 (consOK (r:=⟨b06,p96⟩) atlas06 o96 (consOK (r:=⟨b07,p97⟩) atlas07 o97 nilOK))))) (by decide +kernel)
def row95_1 : List Row := [⟨b13,p93⟩,⟨b14,p94⟩,⟨b15,p95⟩,⟨b16,p96⟩,⟨b17,p97⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check95_1 : Done 3113510400 310 13 95 1 :=
  finish (rs:=row95_1) (by decide) (by decide) (consOK (r:=⟨b13,p93⟩) atlas13 o93 (consOK (r:=⟨b14,p94⟩) atlas14 o94 (consOK (r:=⟨b15,p95⟩) atlas15 o95 (consOK (r:=⟨b16,p96⟩) atlas16 o96 (consOK (r:=⟨b17,p97⟩) atlas17 o97 nilOK))))) (by decide +kernel)
def row96_0 : List Row := [⟨b03,p94⟩,⟨b04,p95⟩,⟨b05,p96⟩,⟨b06,p97⟩,⟨b07,p98⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check96_0 : Done 3113510400 310 13 96 0 :=
  finish (rs:=row96_0) (by decide) (by decide) (consOK (r:=⟨b03,p94⟩) atlas03 o94 (consOK (r:=⟨b04,p95⟩) atlas04 o95 (consOK (r:=⟨b05,p96⟩) atlas05 o96 (consOK (r:=⟨b06,p97⟩) atlas06 o97 (consOK (r:=⟨b07,p98⟩) atlas07 o98 nilOK))))) (by decide +kernel)
def row96_1 : List Row := [⟨b13,p94⟩,⟨b14,p95⟩,⟨b15,p96⟩,⟨b16,p97⟩,⟨b17,p98⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check96_1 : Done 3113510400 310 13 96 1 :=
  finish (rs:=row96_1) (by decide) (by decide) (consOK (r:=⟨b13,p94⟩) atlas13 o94 (consOK (r:=⟨b14,p95⟩) atlas14 o95 (consOK (r:=⟨b15,p96⟩) atlas15 o96 (consOK (r:=⟨b16,p97⟩) atlas16 o97 (consOK (r:=⟨b17,p98⟩) atlas17 o98 nilOK))))) (by decide +kernel)
def row97_0 : List Row := [⟨b03,p95⟩,⟨b04,p96⟩,⟨b05,p97⟩,⟨b06,p98⟩,⟨b07,p99⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check97_0 : Done 3113510400 310 13 97 0 :=
  finish (rs:=row97_0) (by decide) (by decide) (consOK (r:=⟨b03,p95⟩) atlas03 o95 (consOK (r:=⟨b04,p96⟩) atlas04 o96 (consOK (r:=⟨b05,p97⟩) atlas05 o97 (consOK (r:=⟨b06,p98⟩) atlas06 o98 (consOK (r:=⟨b07,p99⟩) atlas07 o99 nilOK))))) (by decide +kernel)
def row97_1 : List Row := [⟨b13,p95⟩,⟨b14,p96⟩,⟨b15,p97⟩,⟨b16,p98⟩,⟨b17,p99⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check97_1 : Done 3113510400 310 13 97 1 :=
  finish (rs:=row97_1) (by decide) (by decide) (consOK (r:=⟨b13,p95⟩) atlas13 o95 (consOK (r:=⟨b14,p96⟩) atlas14 o96 (consOK (r:=⟨b15,p97⟩) atlas15 o97 (consOK (r:=⟨b16,p98⟩) atlas16 o98 (consOK (r:=⟨b17,p99⟩) atlas17 o99 nilOK))))) (by decide +kernel)
def row98_0 : List Row := [⟨b03,p96⟩,⟨b04,p97⟩,⟨b05,p98⟩,⟨b06,p99⟩,⟨b07,p100⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check98_0 : Done 3113510400 310 13 98 0 :=
  finish (rs:=row98_0) (by decide) (by decide) (consOK (r:=⟨b03,p96⟩) atlas03 o96 (consOK (r:=⟨b04,p97⟩) atlas04 o97 (consOK (r:=⟨b05,p98⟩) atlas05 o98 (consOK (r:=⟨b06,p99⟩) atlas06 o99 (consOK (r:=⟨b07,p100⟩) atlas07 o100 nilOK))))) (by decide +kernel)
def row98_1 : List Row := [⟨b13,p96⟩,⟨b14,p97⟩,⟨b15,p98⟩,⟨b16,p99⟩,⟨b17,p100⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check98_1 : Done 3113510400 310 13 98 1 :=
  finish (rs:=row98_1) (by decide) (by decide) (consOK (r:=⟨b13,p96⟩) atlas13 o96 (consOK (r:=⟨b14,p97⟩) atlas14 o97 (consOK (r:=⟨b15,p98⟩) atlas15 o98 (consOK (r:=⟨b16,p99⟩) atlas16 o99 (consOK (r:=⟨b17,p100⟩) atlas17 o100 nilOK))))) (by decide +kernel)
def row99_0 : List Row := [⟨b03,p97⟩,⟨b04,p98⟩,⟨b05,p99⟩,⟨b06,p100⟩,⟨b07,p101⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check99_0 : Done 3113510400 310 13 99 0 :=
  finish (rs:=row99_0) (by decide) (by decide) (consOK (r:=⟨b03,p97⟩) atlas03 o97 (consOK (r:=⟨b04,p98⟩) atlas04 o98 (consOK (r:=⟨b05,p99⟩) atlas05 o99 (consOK (r:=⟨b06,p100⟩) atlas06 o100 (consOK (r:=⟨b07,p101⟩) atlas07 o101 nilOK))))) (by decide +kernel)
def row99_1 : List Row := [⟨b13,p97⟩,⟨b14,p98⟩,⟨b15,p99⟩,⟨b16,p100⟩,⟨b17,p101⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check99_1 : Done 3113510400 310 13 99 1 :=
  finish (rs:=row99_1) (by decide) (by decide) (consOK (r:=⟨b13,p97⟩) atlas13 o97 (consOK (r:=⟨b14,p98⟩) atlas14 o98 (consOK (r:=⟨b15,p99⟩) atlas15 o99 (consOK (r:=⟨b16,p100⟩) atlas16 o100 (consOK (r:=⟨b17,p101⟩) atlas17 o101 nilOK))))) (by decide +kernel)
def row100_0 : List Row := [⟨b03,p98⟩,⟨b04,p99⟩,⟨b05,p100⟩,⟨b06,p101⟩,⟨b07,p102⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check100_0 : Done 3113510400 310 13 100 0 :=
  finish (rs:=row100_0) (by decide) (by decide) (consOK (r:=⟨b03,p98⟩) atlas03 o98 (consOK (r:=⟨b04,p99⟩) atlas04 o99 (consOK (r:=⟨b05,p100⟩) atlas05 o100 (consOK (r:=⟨b06,p101⟩) atlas06 o101 (consOK (r:=⟨b07,p102⟩) atlas07 o102 nilOK))))) (by decide +kernel)
def row100_1 : List Row := [⟨b13,p98⟩,⟨b14,p99⟩,⟨b15,p100⟩,⟨b16,p101⟩,⟨b17,p102⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check100_1 : Done 3113510400 310 13 100 1 :=
  finish (rs:=row100_1) (by decide) (by decide) (consOK (r:=⟨b13,p98⟩) atlas13 o98 (consOK (r:=⟨b14,p99⟩) atlas14 o99 (consOK (r:=⟨b15,p100⟩) atlas15 o100 (consOK (r:=⟨b16,p101⟩) atlas16 o101 (consOK (r:=⟨b17,p102⟩) atlas17 o102 nilOK))))) (by decide +kernel)
def row101_0 : List Row := [⟨b03,p99⟩,⟨b04,p100⟩,⟨b05,p101⟩,⟨b06,p102⟩,⟨b07,p103⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check101_0 : Done 3113510400 310 13 101 0 :=
  finish (rs:=row101_0) (by decide) (by decide) (consOK (r:=⟨b03,p99⟩) atlas03 o99 (consOK (r:=⟨b04,p100⟩) atlas04 o100 (consOK (r:=⟨b05,p101⟩) atlas05 o101 (consOK (r:=⟨b06,p102⟩) atlas06 o102 (consOK (r:=⟨b07,p103⟩) atlas07 o103 nilOK))))) (by decide +kernel)
def row101_1 : List Row := [⟨b13,p99⟩,⟨b14,p100⟩,⟨b15,p101⟩,⟨b16,p102⟩,⟨b17,p103⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check101_1 : Done 3113510400 310 13 101 1 :=
  finish (rs:=row101_1) (by decide) (by decide) (consOK (r:=⟨b13,p99⟩) atlas13 o99 (consOK (r:=⟨b14,p100⟩) atlas14 o100 (consOK (r:=⟨b15,p101⟩) atlas15 o101 (consOK (r:=⟨b16,p102⟩) atlas16 o102 (consOK (r:=⟨b17,p103⟩) atlas17 o103 nilOK))))) (by decide +kernel)
def row102_0 : List Row := [⟨b03,p100⟩,⟨b04,p101⟩,⟨b05,p102⟩,⟨b06,p103⟩,⟨b07,p104⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check102_0 : Done 3113510400 310 13 102 0 :=
  finish (rs:=row102_0) (by decide) (by decide) (consOK (r:=⟨b03,p100⟩) atlas03 o100 (consOK (r:=⟨b04,p101⟩) atlas04 o101 (consOK (r:=⟨b05,p102⟩) atlas05 o102 (consOK (r:=⟨b06,p103⟩) atlas06 o103 (consOK (r:=⟨b07,p104⟩) atlas07 o104 nilOK))))) (by decide +kernel)
def row102_1 : List Row := [⟨b13,p100⟩,⟨b14,p101⟩,⟨b15,p102⟩,⟨b16,p103⟩,⟨b17,p104⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check102_1 : Done 3113510400 310 13 102 1 :=
  finish (rs:=row102_1) (by decide) (by decide) (consOK (r:=⟨b13,p100⟩) atlas13 o100 (consOK (r:=⟨b14,p101⟩) atlas14 o101 (consOK (r:=⟨b15,p102⟩) atlas15 o102 (consOK (r:=⟨b16,p103⟩) atlas16 o103 (consOK (r:=⟨b17,p104⟩) atlas17 o104 nilOK))))) (by decide +kernel)
def row103_0 : List Row := [⟨b03,p101⟩,⟨b04,p102⟩,⟨b05,p103⟩,⟨b06,p104⟩,⟨b07,p105⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check103_0 : Done 3113510400 310 13 103 0 :=
  finish (rs:=row103_0) (by decide) (by decide) (consOK (r:=⟨b03,p101⟩) atlas03 o101 (consOK (r:=⟨b04,p102⟩) atlas04 o102 (consOK (r:=⟨b05,p103⟩) atlas05 o103 (consOK (r:=⟨b06,p104⟩) atlas06 o104 (consOK (r:=⟨b07,p105⟩) atlas07 o105 nilOK))))) (by decide +kernel)
def row103_1 : List Row := [⟨b13,p101⟩,⟨b14,p102⟩,⟨b15,p103⟩,⟨b16,p104⟩,⟨b17,p105⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check103_1 : Done 3113510400 310 13 103 1 :=
  finish (rs:=row103_1) (by decide) (by decide) (consOK (r:=⟨b13,p101⟩) atlas13 o101 (consOK (r:=⟨b14,p102⟩) atlas14 o102 (consOK (r:=⟨b15,p103⟩) atlas15 o103 (consOK (r:=⟨b16,p104⟩) atlas16 o104 (consOK (r:=⟨b17,p105⟩) atlas17 o105 nilOK))))) (by decide +kernel)
def row104_0 : List Row := [⟨b03,p102⟩,⟨b04,p103⟩,⟨b05,p104⟩,⟨b06,p105⟩,⟨b07,p106⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check104_0 : Done 3113510400 310 13 104 0 :=
  finish (rs:=row104_0) (by decide) (by decide) (consOK (r:=⟨b03,p102⟩) atlas03 o102 (consOK (r:=⟨b04,p103⟩) atlas04 o103 (consOK (r:=⟨b05,p104⟩) atlas05 o104 (consOK (r:=⟨b06,p105⟩) atlas06 o105 (consOK (r:=⟨b07,p106⟩) atlas07 o106 nilOK))))) (by decide +kernel)
def row104_1 : List Row := [⟨b13,p102⟩,⟨b14,p103⟩,⟨b15,p104⟩,⟨b16,p105⟩,⟨b17,p106⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check104_1 : Done 3113510400 310 13 104 1 :=
  finish (rs:=row104_1) (by decide) (by decide) (consOK (r:=⟨b13,p102⟩) atlas13 o102 (consOK (r:=⟨b14,p103⟩) atlas14 o103 (consOK (r:=⟨b15,p104⟩) atlas15 o104 (consOK (r:=⟨b16,p105⟩) atlas16 o105 (consOK (r:=⟨b17,p106⟩) atlas17 o106 nilOK))))) (by decide +kernel)
def row105_0 : List Row := [⟨b03,p103⟩,⟨b04,p104⟩,⟨b05,p105⟩,⟨b06,p106⟩,⟨b07,p107⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check105_0 : Done 3113510400 310 13 105 0 :=
  finish (rs:=row105_0) (by decide) (by decide) (consOK (r:=⟨b03,p103⟩) atlas03 o103 (consOK (r:=⟨b04,p104⟩) atlas04 o104 (consOK (r:=⟨b05,p105⟩) atlas05 o105 (consOK (r:=⟨b06,p106⟩) atlas06 o106 (consOK (r:=⟨b07,p107⟩) atlas07 o107 nilOK))))) (by decide +kernel)
def row105_1 : List Row := [⟨b13,p103⟩,⟨b14,p104⟩,⟨b15,p105⟩,⟨b16,p106⟩,⟨b17,p107⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check105_1 : Done 3113510400 310 13 105 1 :=
  finish (rs:=row105_1) (by decide) (by decide) (consOK (r:=⟨b13,p103⟩) atlas13 o103 (consOK (r:=⟨b14,p104⟩) atlas14 o104 (consOK (r:=⟨b15,p105⟩) atlas15 o105 (consOK (r:=⟨b16,p106⟩) atlas16 o106 (consOK (r:=⟨b17,p107⟩) atlas17 o107 nilOK))))) (by decide +kernel)
def row106_0 : List Row := [⟨b03,p104⟩,⟨b04,p105⟩,⟨b05,p106⟩,⟨b06,p107⟩,⟨b07,p108⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check106_0 : Done 3113510400 310 13 106 0 :=
  finish (rs:=row106_0) (by decide) (by decide) (consOK (r:=⟨b03,p104⟩) atlas03 o104 (consOK (r:=⟨b04,p105⟩) atlas04 o105 (consOK (r:=⟨b05,p106⟩) atlas05 o106 (consOK (r:=⟨b06,p107⟩) atlas06 o107 (consOK (r:=⟨b07,p108⟩) atlas07 o108 nilOK))))) (by decide +kernel)
def row106_1 : List Row := [⟨b13,p104⟩,⟨b14,p105⟩,⟨b15,p106⟩,⟨b16,p107⟩,⟨b17,p108⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check106_1 : Done 3113510400 310 13 106 1 :=
  finish (rs:=row106_1) (by decide) (by decide) (consOK (r:=⟨b13,p104⟩) atlas13 o104 (consOK (r:=⟨b14,p105⟩) atlas14 o105 (consOK (r:=⟨b15,p106⟩) atlas15 o106 (consOK (r:=⟨b16,p107⟩) atlas16 o107 (consOK (r:=⟨b17,p108⟩) atlas17 o108 nilOK))))) (by decide +kernel)
def row107_0 : List Row := [⟨b03,p105⟩,⟨b04,p106⟩,⟨b05,p107⟩,⟨b06,p108⟩,⟨b07,p109⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check107_0 : Done 3113510400 310 13 107 0 :=
  finish (rs:=row107_0) (by decide) (by decide) (consOK (r:=⟨b03,p105⟩) atlas03 o105 (consOK (r:=⟨b04,p106⟩) atlas04 o106 (consOK (r:=⟨b05,p107⟩) atlas05 o107 (consOK (r:=⟨b06,p108⟩) atlas06 o108 (consOK (r:=⟨b07,p109⟩) atlas07 o109 nilOK))))) (by decide +kernel)
def row107_1 : List Row := [⟨b13,p105⟩,⟨b14,p106⟩,⟨b15,p107⟩,⟨b16,p108⟩,⟨b17,p109⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check107_1 : Done 3113510400 310 13 107 1 :=
  finish (rs:=row107_1) (by decide) (by decide) (consOK (r:=⟨b13,p105⟩) atlas13 o105 (consOK (r:=⟨b14,p106⟩) atlas14 o106 (consOK (r:=⟨b15,p107⟩) atlas15 o107 (consOK (r:=⟨b16,p108⟩) atlas16 o108 (consOK (r:=⟨b17,p109⟩) atlas17 o109 nilOK))))) (by decide +kernel)
def row108_0 : List Row := [⟨b03,p106⟩,⟨b04,p107⟩,⟨b05,p108⟩,⟨b06,p109⟩,⟨b07,p110⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check108_0 : Done 3113510400 310 13 108 0 :=
  finish (rs:=row108_0) (by decide) (by decide) (consOK (r:=⟨b03,p106⟩) atlas03 o106 (consOK (r:=⟨b04,p107⟩) atlas04 o107 (consOK (r:=⟨b05,p108⟩) atlas05 o108 (consOK (r:=⟨b06,p109⟩) atlas06 o109 (consOK (r:=⟨b07,p110⟩) atlas07 o110 nilOK))))) (by decide +kernel)
def row108_1 : List Row := [⟨b13,p106⟩,⟨b14,p107⟩,⟨b15,p108⟩,⟨b16,p109⟩,⟨b17,p110⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check108_1 : Done 3113510400 310 13 108 1 :=
  finish (rs:=row108_1) (by decide) (by decide) (consOK (r:=⟨b13,p106⟩) atlas13 o106 (consOK (r:=⟨b14,p107⟩) atlas14 o107 (consOK (r:=⟨b15,p108⟩) atlas15 o108 (consOK (r:=⟨b16,p109⟩) atlas16 o109 (consOK (r:=⟨b17,p110⟩) atlas17 o110 nilOK))))) (by decide +kernel)
def row109_0 : List Row := [⟨b03,p107⟩,⟨b04,p108⟩,⟨b05,p109⟩,⟨b06,p110⟩,⟨b07,p111⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check109_0 : Done 3113510400 310 13 109 0 :=
  finish (rs:=row109_0) (by decide) (by decide) (consOK (r:=⟨b03,p107⟩) atlas03 o107 (consOK (r:=⟨b04,p108⟩) atlas04 o108 (consOK (r:=⟨b05,p109⟩) atlas05 o109 (consOK (r:=⟨b06,p110⟩) atlas06 o110 (consOK (r:=⟨b07,p111⟩) atlas07 o111 nilOK))))) (by decide +kernel)
def row109_1 : List Row := [⟨b13,p107⟩,⟨b14,p108⟩,⟨b15,p109⟩,⟨b16,p110⟩,⟨b17,p111⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check109_1 : Done 3113510400 310 13 109 1 :=
  finish (rs:=row109_1) (by decide) (by decide) (consOK (r:=⟨b13,p107⟩) atlas13 o107 (consOK (r:=⟨b14,p108⟩) atlas14 o108 (consOK (r:=⟨b15,p109⟩) atlas15 o109 (consOK (r:=⟨b16,p110⟩) atlas16 o110 (consOK (r:=⟨b17,p111⟩) atlas17 o111 nilOK))))) (by decide +kernel)
def row110_0 : List Row := [⟨b03,p108⟩,⟨b04,p109⟩,⟨b05,p110⟩,⟨b06,p111⟩,⟨b07,p112⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check110_0 : Done 3113510400 310 13 110 0 :=
  finish (rs:=row110_0) (by decide) (by decide) (consOK (r:=⟨b03,p108⟩) atlas03 o108 (consOK (r:=⟨b04,p109⟩) atlas04 o109 (consOK (r:=⟨b05,p110⟩) atlas05 o110 (consOK (r:=⟨b06,p111⟩) atlas06 o111 (consOK (r:=⟨b07,p112⟩) atlas07 o112 nilOK))))) (by decide +kernel)
def row110_1 : List Row := [⟨b13,p108⟩,⟨b14,p109⟩,⟨b15,p110⟩,⟨b16,p111⟩,⟨b17,p112⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check110_1 : Done 3113510400 310 13 110 1 :=
  finish (rs:=row110_1) (by decide) (by decide) (consOK (r:=⟨b13,p108⟩) atlas13 o108 (consOK (r:=⟨b14,p109⟩) atlas14 o109 (consOK (r:=⟨b15,p110⟩) atlas15 o110 (consOK (r:=⟨b16,p111⟩) atlas16 o111 (consOK (r:=⟨b17,p112⟩) atlas17 o112 nilOK))))) (by decide +kernel)
def row111_0 : List Row := [⟨b03,p109⟩,⟨b04,p110⟩,⟨b05,p111⟩,⟨b06,p112⟩,⟨b07,p113⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check111_0 : Done 3113510400 310 13 111 0 :=
  finish (rs:=row111_0) (by decide) (by decide) (consOK (r:=⟨b03,p109⟩) atlas03 o109 (consOK (r:=⟨b04,p110⟩) atlas04 o110 (consOK (r:=⟨b05,p111⟩) atlas05 o111 (consOK (r:=⟨b06,p112⟩) atlas06 o112 (consOK (r:=⟨b07,p113⟩) atlas07 o113 nilOK))))) (by decide +kernel)
def row111_1 : List Row := [⟨b13,p109⟩,⟨b14,p110⟩,⟨b15,p111⟩,⟨b16,p112⟩,⟨b17,p113⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check111_1 : Done 3113510400 310 13 111 1 :=
  finish (rs:=row111_1) (by decide) (by decide) (consOK (r:=⟨b13,p109⟩) atlas13 o109 (consOK (r:=⟨b14,p110⟩) atlas14 o110 (consOK (r:=⟨b15,p111⟩) atlas15 o111 (consOK (r:=⟨b16,p112⟩) atlas16 o112 (consOK (r:=⟨b17,p113⟩) atlas17 o113 nilOK))))) (by decide +kernel)
def row112_0 : List Row := [⟨b03,p110⟩,⟨b04,p111⟩,⟨b05,p112⟩,⟨b06,p113⟩,⟨b07,p114⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check112_0 : Done 3113510400 310 13 112 0 :=
  finish (rs:=row112_0) (by decide) (by decide) (consOK (r:=⟨b03,p110⟩) atlas03 o110 (consOK (r:=⟨b04,p111⟩) atlas04 o111 (consOK (r:=⟨b05,p112⟩) atlas05 o112 (consOK (r:=⟨b06,p113⟩) atlas06 o113 (consOK (r:=⟨b07,p114⟩) atlas07 o114 nilOK))))) (by decide +kernel)
def row112_1 : List Row := [⟨b13,p110⟩,⟨b14,p111⟩,⟨b15,p112⟩,⟨b16,p113⟩,⟨b17,p114⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check112_1 : Done 3113510400 310 13 112 1 :=
  finish (rs:=row112_1) (by decide) (by decide) (consOK (r:=⟨b13,p110⟩) atlas13 o110 (consOK (r:=⟨b14,p111⟩) atlas14 o111 (consOK (r:=⟨b15,p112⟩) atlas15 o112 (consOK (r:=⟨b16,p113⟩) atlas16 o113 (consOK (r:=⟨b17,p114⟩) atlas17 o114 nilOK))))) (by decide +kernel)
def row113_0 : List Row := [⟨b03,p111⟩,⟨b04,p112⟩,⟨b05,p113⟩,⟨b06,p114⟩,⟨b07,p115⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check113_0 : Done 3113510400 310 13 113 0 :=
  finish (rs:=row113_0) (by decide) (by decide) (consOK (r:=⟨b03,p111⟩) atlas03 o111 (consOK (r:=⟨b04,p112⟩) atlas04 o112 (consOK (r:=⟨b05,p113⟩) atlas05 o113 (consOK (r:=⟨b06,p114⟩) atlas06 o114 (consOK (r:=⟨b07,p115⟩) atlas07 o115 nilOK))))) (by decide +kernel)
def row113_1 : List Row := [⟨b13,p111⟩,⟨b14,p112⟩,⟨b15,p113⟩,⟨b16,p114⟩,⟨b17,p115⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check113_1 : Done 3113510400 310 13 113 1 :=
  finish (rs:=row113_1) (by decide) (by decide) (consOK (r:=⟨b13,p111⟩) atlas13 o111 (consOK (r:=⟨b14,p112⟩) atlas14 o112 (consOK (r:=⟨b15,p113⟩) atlas15 o113 (consOK (r:=⟨b16,p114⟩) atlas16 o114 (consOK (r:=⟨b17,p115⟩) atlas17 o115 nilOK))))) (by decide +kernel)
def row114_0 : List Row := [⟨b03,p112⟩,⟨b04,p113⟩,⟨b05,p114⟩,⟨b06,p115⟩,⟨b07,p116⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check114_0 : Done 3113510400 310 13 114 0 :=
  finish (rs:=row114_0) (by decide) (by decide) (consOK (r:=⟨b03,p112⟩) atlas03 o112 (consOK (r:=⟨b04,p113⟩) atlas04 o113 (consOK (r:=⟨b05,p114⟩) atlas05 o114 (consOK (r:=⟨b06,p115⟩) atlas06 o115 (consOK (r:=⟨b07,p116⟩) atlas07 o116 nilOK))))) (by decide +kernel)
def row114_1 : List Row := [⟨b13,p112⟩,⟨b14,p113⟩,⟨b15,p114⟩,⟨b16,p115⟩,⟨b17,p116⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check114_1 : Done 3113510400 310 13 114 1 :=
  finish (rs:=row114_1) (by decide) (by decide) (consOK (r:=⟨b13,p112⟩) atlas13 o112 (consOK (r:=⟨b14,p113⟩) atlas14 o113 (consOK (r:=⟨b15,p114⟩) atlas15 o114 (consOK (r:=⟨b16,p115⟩) atlas16 o115 (consOK (r:=⟨b17,p116⟩) atlas17 o116 nilOK))))) (by decide +kernel)
def row115_0 : List Row := [⟨b03,p113⟩,⟨b04,p114⟩,⟨b05,p115⟩,⟨b06,p116⟩,⟨b07,p117⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check115_0 : Done 3113510400 310 13 115 0 :=
  finish (rs:=row115_0) (by decide) (by decide) (consOK (r:=⟨b03,p113⟩) atlas03 o113 (consOK (r:=⟨b04,p114⟩) atlas04 o114 (consOK (r:=⟨b05,p115⟩) atlas05 o115 (consOK (r:=⟨b06,p116⟩) atlas06 o116 (consOK (r:=⟨b07,p117⟩) atlas07 o117 nilOK))))) (by decide +kernel)
def row115_1 : List Row := [⟨b13,p113⟩,⟨b14,p114⟩,⟨b15,p115⟩,⟨b16,p116⟩,⟨b17,p117⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check115_1 : Done 3113510400 310 13 115 1 :=
  finish (rs:=row115_1) (by decide) (by decide) (consOK (r:=⟨b13,p113⟩) atlas13 o113 (consOK (r:=⟨b14,p114⟩) atlas14 o114 (consOK (r:=⟨b15,p115⟩) atlas15 o115 (consOK (r:=⟨b16,p116⟩) atlas16 o116 (consOK (r:=⟨b17,p117⟩) atlas17 o117 nilOK))))) (by decide +kernel)
def row116_0 : List Row := [⟨b03,p114⟩,⟨b04,p115⟩,⟨b05,p116⟩,⟨b06,p117⟩,⟨b07,p118⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check116_0 : Done 3113510400 310 13 116 0 :=
  finish (rs:=row116_0) (by decide) (by decide) (consOK (r:=⟨b03,p114⟩) atlas03 o114 (consOK (r:=⟨b04,p115⟩) atlas04 o115 (consOK (r:=⟨b05,p116⟩) atlas05 o116 (consOK (r:=⟨b06,p117⟩) atlas06 o117 (consOK (r:=⟨b07,p118⟩) atlas07 o118 nilOK))))) (by decide +kernel)
def row116_1 : List Row := [⟨b13,p114⟩,⟨b14,p115⟩,⟨b15,p116⟩,⟨b16,p117⟩,⟨b17,p118⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check116_1 : Done 3113510400 310 13 116 1 :=
  finish (rs:=row116_1) (by decide) (by decide) (consOK (r:=⟨b13,p114⟩) atlas13 o114 (consOK (r:=⟨b14,p115⟩) atlas14 o115 (consOK (r:=⟨b15,p116⟩) atlas15 o116 (consOK (r:=⟨b16,p117⟩) atlas16 o117 (consOK (r:=⟨b17,p118⟩) atlas17 o118 nilOK))))) (by decide +kernel)
def row117_0 : List Row := [⟨b03,p115⟩,⟨b04,p116⟩,⟨b05,p117⟩,⟨b06,p118⟩,⟨b07,p119⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check117_0 : Done 3113510400 310 13 117 0 :=
  finish (rs:=row117_0) (by decide) (by decide) (consOK (r:=⟨b03,p115⟩) atlas03 o115 (consOK (r:=⟨b04,p116⟩) atlas04 o116 (consOK (r:=⟨b05,p117⟩) atlas05 o117 (consOK (r:=⟨b06,p118⟩) atlas06 o118 (consOK (r:=⟨b07,p119⟩) atlas07 o119 nilOK))))) (by decide +kernel)
def row117_1 : List Row := [⟨b13,p115⟩,⟨b14,p116⟩,⟨b15,p117⟩,⟨b16,p118⟩,⟨b17,p119⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check117_1 : Done 3113510400 310 13 117 1 :=
  finish (rs:=row117_1) (by decide) (by decide) (consOK (r:=⟨b13,p115⟩) atlas13 o115 (consOK (r:=⟨b14,p116⟩) atlas14 o116 (consOK (r:=⟨b15,p117⟩) atlas15 o117 (consOK (r:=⟨b16,p118⟩) atlas16 o118 (consOK (r:=⟨b17,p119⟩) atlas17 o119 nilOK))))) (by decide +kernel)
def row118_0 : List Row := [⟨b03,p116⟩,⟨b04,p117⟩,⟨b05,p118⟩,⟨b06,p119⟩,⟨b07,p120⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check118_0 : Done 3113510400 310 13 118 0 :=
  finish (rs:=row118_0) (by decide) (by decide) (consOK (r:=⟨b03,p116⟩) atlas03 o116 (consOK (r:=⟨b04,p117⟩) atlas04 o117 (consOK (r:=⟨b05,p118⟩) atlas05 o118 (consOK (r:=⟨b06,p119⟩) atlas06 o119 (consOK (r:=⟨b07,p120⟩) atlas07 o120 nilOK))))) (by decide +kernel)
def row118_1 : List Row := [⟨b13,p116⟩,⟨b14,p117⟩,⟨b15,p118⟩,⟨b16,p119⟩,⟨b17,p120⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check118_1 : Done 3113510400 310 13 118 1 :=
  finish (rs:=row118_1) (by decide) (by decide) (consOK (r:=⟨b13,p116⟩) atlas13 o116 (consOK (r:=⟨b14,p117⟩) atlas14 o117 (consOK (r:=⟨b15,p118⟩) atlas15 o118 (consOK (r:=⟨b16,p119⟩) atlas16 o119 (consOK (r:=⟨b17,p120⟩) atlas17 o120 nilOK))))) (by decide +kernel)
def row119_0 : List Row := [⟨b03,p117⟩,⟨b04,p118⟩,⟨b05,p119⟩,⟨b06,p120⟩,⟨b07,p121⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check119_0 : Done 3113510400 310 13 119 0 :=
  finish (rs:=row119_0) (by decide) (by decide) (consOK (r:=⟨b03,p117⟩) atlas03 o117 (consOK (r:=⟨b04,p118⟩) atlas04 o118 (consOK (r:=⟨b05,p119⟩) atlas05 o119 (consOK (r:=⟨b06,p120⟩) atlas06 o120 (consOK (r:=⟨b07,p121⟩) atlas07 o121 nilOK))))) (by decide +kernel)
def row119_1 : List Row := [⟨b13,p117⟩,⟨b14,p118⟩,⟨b15,p119⟩,⟨b16,p120⟩,⟨b17,p121⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check119_1 : Done 3113510400 310 13 119 1 :=
  finish (rs:=row119_1) (by decide) (by decide) (consOK (r:=⟨b13,p117⟩) atlas13 o117 (consOK (r:=⟨b14,p118⟩) atlas14 o118 (consOK (r:=⟨b15,p119⟩) atlas15 o119 (consOK (r:=⟨b16,p120⟩) atlas16 o120 (consOK (r:=⟨b17,p121⟩) atlas17 o121 nilOK))))) (by decide +kernel)
def row120_0 : List Row := [⟨b03,p118⟩,⟨b04,p119⟩,⟨b05,p120⟩,⟨b06,p121⟩,⟨b07,p122⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check120_0 : Done 3113510400 310 13 120 0 :=
  finish (rs:=row120_0) (by decide) (by decide) (consOK (r:=⟨b03,p118⟩) atlas03 o118 (consOK (r:=⟨b04,p119⟩) atlas04 o119 (consOK (r:=⟨b05,p120⟩) atlas05 o120 (consOK (r:=⟨b06,p121⟩) atlas06 o121 (consOK (r:=⟨b07,p122⟩) atlas07 o122 nilOK))))) (by decide +kernel)
def row120_1 : List Row := [⟨b13,p118⟩,⟨b14,p119⟩,⟨b15,p120⟩,⟨b16,p121⟩,⟨b17,p122⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check120_1 : Done 3113510400 310 13 120 1 :=
  finish (rs:=row120_1) (by decide) (by decide) (consOK (r:=⟨b13,p118⟩) atlas13 o118 (consOK (r:=⟨b14,p119⟩) atlas14 o119 (consOK (r:=⟨b15,p120⟩) atlas15 o120 (consOK (r:=⟨b16,p121⟩) atlas16 o121 (consOK (r:=⟨b17,p122⟩) atlas17 o122 nilOK))))) (by decide +kernel)
def row121_0 : List Row := [⟨b03,p119⟩,⟨b04,p120⟩,⟨b05,p121⟩,⟨b06,p122⟩,⟨b07,p123⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check121_0 : Done 3113510400 310 13 121 0 :=
  finish (rs:=row121_0) (by decide) (by decide) (consOK (r:=⟨b03,p119⟩) atlas03 o119 (consOK (r:=⟨b04,p120⟩) atlas04 o120 (consOK (r:=⟨b05,p121⟩) atlas05 o121 (consOK (r:=⟨b06,p122⟩) atlas06 o122 (consOK (r:=⟨b07,p123⟩) atlas07 o123 nilOK))))) (by decide +kernel)
def row121_1 : List Row := [⟨b13,p119⟩,⟨b14,p120⟩,⟨b15,p121⟩,⟨b16,p122⟩,⟨b17,p123⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check121_1 : Done 3113510400 310 13 121 1 :=
  finish (rs:=row121_1) (by decide) (by decide) (consOK (r:=⟨b13,p119⟩) atlas13 o119 (consOK (r:=⟨b14,p120⟩) atlas14 o120 (consOK (r:=⟨b15,p121⟩) atlas15 o121 (consOK (r:=⟨b16,p122⟩) atlas16 o122 (consOK (r:=⟨b17,p123⟩) atlas17 o123 nilOK))))) (by decide +kernel)
def row122_0 : List Row := [⟨b03,p120⟩,⟨b04,p121⟩,⟨b05,p122⟩,⟨b06,p123⟩,⟨b07,p124⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check122_0 : Done 3113510400 310 13 122 0 :=
  finish (rs:=row122_0) (by decide) (by decide) (consOK (r:=⟨b03,p120⟩) atlas03 o120 (consOK (r:=⟨b04,p121⟩) atlas04 o121 (consOK (r:=⟨b05,p122⟩) atlas05 o122 (consOK (r:=⟨b06,p123⟩) atlas06 o123 (consOK (r:=⟨b07,p124⟩) atlas07 o124 nilOK))))) (by decide +kernel)
def row122_1 : List Row := [⟨b13,p120⟩,⟨b14,p121⟩,⟨b15,p122⟩,⟨b16,p123⟩,⟨b17,p124⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check122_1 : Done 3113510400 310 13 122 1 :=
  finish (rs:=row122_1) (by decide) (by decide) (consOK (r:=⟨b13,p120⟩) atlas13 o120 (consOK (r:=⟨b14,p121⟩) atlas14 o121 (consOK (r:=⟨b15,p122⟩) atlas15 o122 (consOK (r:=⟨b16,p123⟩) atlas16 o123 (consOK (r:=⟨b17,p124⟩) atlas17 o124 nilOK))))) (by decide +kernel)
def row123_0 : List Row := [⟨b03,p121⟩,⟨b04,p122⟩,⟨b05,p123⟩,⟨b06,p124⟩,⟨b07,p125⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check123_0 : Done 3113510400 310 13 123 0 :=
  finish (rs:=row123_0) (by decide) (by decide) (consOK (r:=⟨b03,p121⟩) atlas03 o121 (consOK (r:=⟨b04,p122⟩) atlas04 o122 (consOK (r:=⟨b05,p123⟩) atlas05 o123 (consOK (r:=⟨b06,p124⟩) atlas06 o124 (consOK (r:=⟨b07,p125⟩) atlas07 o125 nilOK))))) (by decide +kernel)
def row123_1 : List Row := [⟨b13,p121⟩,⟨b14,p122⟩,⟨b15,p123⟩,⟨b16,p124⟩,⟨b17,p125⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check123_1 : Done 3113510400 310 13 123 1 :=
  finish (rs:=row123_1) (by decide) (by decide) (consOK (r:=⟨b13,p121⟩) atlas13 o121 (consOK (r:=⟨b14,p122⟩) atlas14 o122 (consOK (r:=⟨b15,p123⟩) atlas15 o123 (consOK (r:=⟨b16,p124⟩) atlas16 o124 (consOK (r:=⟨b17,p125⟩) atlas17 o125 nilOK))))) (by decide +kernel)
def row124_0 : List Row := [⟨b03,p122⟩,⟨b04,p123⟩,⟨b05,p124⟩,⟨b06,p125⟩,⟨b07,p126⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check124_0 : Done 3113510400 310 13 124 0 :=
  finish (rs:=row124_0) (by decide) (by decide) (consOK (r:=⟨b03,p122⟩) atlas03 o122 (consOK (r:=⟨b04,p123⟩) atlas04 o123 (consOK (r:=⟨b05,p124⟩) atlas05 o124 (consOK (r:=⟨b06,p125⟩) atlas06 o125 (consOK (r:=⟨b07,p126⟩) atlas07 o126 nilOK))))) (by decide +kernel)
def row124_1 : List Row := [⟨b13,p122⟩,⟨b14,p123⟩,⟨b15,p124⟩,⟨b16,p125⟩,⟨b17,p126⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check124_1 : Done 3113510400 310 13 124 1 :=
  finish (rs:=row124_1) (by decide) (by decide) (consOK (r:=⟨b13,p122⟩) atlas13 o122 (consOK (r:=⟨b14,p123⟩) atlas14 o123 (consOK (r:=⟨b15,p124⟩) atlas15 o124 (consOK (r:=⟨b16,p125⟩) atlas16 o125 (consOK (r:=⟨b17,p126⟩) atlas17 o126 nilOK))))) (by decide +kernel)
def row125_0 : List Row := [⟨b03,p123⟩,⟨b04,p124⟩,⟨b05,p125⟩,⟨b06,p126⟩,⟨b07,p127⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check125_0 : Done 3113510400 310 13 125 0 :=
  finish (rs:=row125_0) (by decide) (by decide) (consOK (r:=⟨b03,p123⟩) atlas03 o123 (consOK (r:=⟨b04,p124⟩) atlas04 o124 (consOK (r:=⟨b05,p125⟩) atlas05 o125 (consOK (r:=⟨b06,p126⟩) atlas06 o126 (consOK (r:=⟨b07,p127⟩) atlas07 o127 nilOK))))) (by decide +kernel)
def row125_1 : List Row := [⟨b13,p123⟩,⟨b14,p124⟩,⟨b15,p125⟩,⟨b16,p126⟩,⟨b17,p127⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check125_1 : Done 3113510400 310 13 125 1 :=
  finish (rs:=row125_1) (by decide) (by decide) (consOK (r:=⟨b13,p123⟩) atlas13 o123 (consOK (r:=⟨b14,p124⟩) atlas14 o124 (consOK (r:=⟨b15,p125⟩) atlas15 o125 (consOK (r:=⟨b16,p126⟩) atlas16 o126 (consOK (r:=⟨b17,p127⟩) atlas17 o127 nilOK))))) (by decide +kernel)
def row126_0 : List Row := [⟨b03,p124⟩,⟨b04,p125⟩,⟨b05,p126⟩,⟨b06,p127⟩,⟨b07,p128⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check126_0 : Done 3113510400 310 13 126 0 :=
  finish (rs:=row126_0) (by decide) (by decide) (consOK (r:=⟨b03,p124⟩) atlas03 o124 (consOK (r:=⟨b04,p125⟩) atlas04 o125 (consOK (r:=⟨b05,p126⟩) atlas05 o126 (consOK (r:=⟨b06,p127⟩) atlas06 o127 (consOK (r:=⟨b07,p128⟩) atlas07 o128 nilOK))))) (by decide +kernel)
def row126_1 : List Row := [⟨b13,p124⟩,⟨b14,p125⟩,⟨b15,p126⟩,⟨b16,p127⟩,⟨b17,p128⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check126_1 : Done 3113510400 310 13 126 1 :=
  finish (rs:=row126_1) (by decide) (by decide) (consOK (r:=⟨b13,p124⟩) atlas13 o124 (consOK (r:=⟨b14,p125⟩) atlas14 o125 (consOK (r:=⟨b15,p126⟩) atlas15 o126 (consOK (r:=⟨b16,p127⟩) atlas16 o127 (consOK (r:=⟨b17,p128⟩) atlas17 o128 nilOK))))) (by decide +kernel)
def row127_0 : List Row := [⟨b03,p125⟩,⟨b04,p126⟩,⟨b05,p127⟩,⟨b06,p128⟩,⟨b07,p129⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check127_0 : Done 3113510400 310 13 127 0 :=
  finish (rs:=row127_0) (by decide) (by decide) (consOK (r:=⟨b03,p125⟩) atlas03 o125 (consOK (r:=⟨b04,p126⟩) atlas04 o126 (consOK (r:=⟨b05,p127⟩) atlas05 o127 (consOK (r:=⟨b06,p128⟩) atlas06 o128 (consOK (r:=⟨b07,p129⟩) atlas07 o129 nilOK))))) (by decide +kernel)
def row127_1 : List Row := [⟨b13,p125⟩,⟨b14,p126⟩,⟨b15,p127⟩,⟨b16,p128⟩,⟨b17,p129⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check127_1 : Done 3113510400 310 13 127 1 :=
  finish (rs:=row127_1) (by decide) (by decide) (consOK (r:=⟨b13,p125⟩) atlas13 o125 (consOK (r:=⟨b14,p126⟩) atlas14 o126 (consOK (r:=⟨b15,p127⟩) atlas15 o127 (consOK (r:=⟨b16,p128⟩) atlas16 o128 (consOK (r:=⟨b17,p129⟩) atlas17 o129 nilOK))))) (by decide +kernel)
def row128_0 : List Row := [⟨b03,p126⟩,⟨b04,p127⟩,⟨b05,p128⟩,⟨b06,p129⟩,⟨b07,p130⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check128_0 : Done 3113510400 310 13 128 0 :=
  finish (rs:=row128_0) (by decide) (by decide) (consOK (r:=⟨b03,p126⟩) atlas03 o126 (consOK (r:=⟨b04,p127⟩) atlas04 o127 (consOK (r:=⟨b05,p128⟩) atlas05 o128 (consOK (r:=⟨b06,p129⟩) atlas06 o129 (consOK (r:=⟨b07,p130⟩) atlas07 o130 nilOK))))) (by decide +kernel)
def row128_1 : List Row := [⟨b13,p126⟩,⟨b14,p127⟩,⟨b15,p128⟩,⟨b16,p129⟩,⟨b17,p130⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check128_1 : Done 3113510400 310 13 128 1 :=
  finish (rs:=row128_1) (by decide) (by decide) (consOK (r:=⟨b13,p126⟩) atlas13 o126 (consOK (r:=⟨b14,p127⟩) atlas14 o127 (consOK (r:=⟨b15,p128⟩) atlas15 o128 (consOK (r:=⟨b16,p129⟩) atlas16 o129 (consOK (r:=⟨b17,p130⟩) atlas17 o130 nilOK))))) (by decide +kernel)
def row129_0 : List Row := [⟨b03,p127⟩,⟨b04,p128⟩,⟨b05,p129⟩,⟨b06,p130⟩,⟨b07,p131⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check129_0 : Done 3113510400 310 13 129 0 :=
  finish (rs:=row129_0) (by decide) (by decide) (consOK (r:=⟨b03,p127⟩) atlas03 o127 (consOK (r:=⟨b04,p128⟩) atlas04 o128 (consOK (r:=⟨b05,p129⟩) atlas05 o129 (consOK (r:=⟨b06,p130⟩) atlas06 o130 (consOK (r:=⟨b07,p131⟩) atlas07 o131 nilOK))))) (by decide +kernel)
def row129_1 : List Row := [⟨b13,p127⟩,⟨b14,p128⟩,⟨b15,p129⟩,⟨b16,p130⟩,⟨b17,p131⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check129_1 : Done 3113510400 310 13 129 1 :=
  finish (rs:=row129_1) (by decide) (by decide) (consOK (r:=⟨b13,p127⟩) atlas13 o127 (consOK (r:=⟨b14,p128⟩) atlas14 o128 (consOK (r:=⟨b15,p129⟩) atlas15 o129 (consOK (r:=⟨b16,p130⟩) atlas16 o130 (consOK (r:=⟨b17,p131⟩) atlas17 o131 nilOK))))) (by decide +kernel)
def row130_0 : List Row := [⟨b03,p128⟩,⟨b04,p129⟩,⟨b05,p130⟩,⟨b06,p131⟩,⟨b07,p132⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check130_0 : Done 3113510400 310 13 130 0 :=
  finish (rs:=row130_0) (by decide) (by decide) (consOK (r:=⟨b03,p128⟩) atlas03 o128 (consOK (r:=⟨b04,p129⟩) atlas04 o129 (consOK (r:=⟨b05,p130⟩) atlas05 o130 (consOK (r:=⟨b06,p131⟩) atlas06 o131 (consOK (r:=⟨b07,p132⟩) atlas07 o132 nilOK))))) (by decide +kernel)
def row130_1 : List Row := [⟨b13,p128⟩,⟨b14,p129⟩,⟨b15,p130⟩,⟨b16,p131⟩,⟨b17,p132⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check130_1 : Done 3113510400 310 13 130 1 :=
  finish (rs:=row130_1) (by decide) (by decide) (consOK (r:=⟨b13,p128⟩) atlas13 o128 (consOK (r:=⟨b14,p129⟩) atlas14 o129 (consOK (r:=⟨b15,p130⟩) atlas15 o130 (consOK (r:=⟨b16,p131⟩) atlas16 o131 (consOK (r:=⟨b17,p132⟩) atlas17 o132 nilOK))))) (by decide +kernel)
def row131_0 : List Row := [⟨b03,p129⟩,⟨b04,p130⟩,⟨b05,p131⟩,⟨b06,p132⟩,⟨b07,p133⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check131_0 : Done 3113510400 310 13 131 0 :=
  finish (rs:=row131_0) (by decide) (by decide) (consOK (r:=⟨b03,p129⟩) atlas03 o129 (consOK (r:=⟨b04,p130⟩) atlas04 o130 (consOK (r:=⟨b05,p131⟩) atlas05 o131 (consOK (r:=⟨b06,p132⟩) atlas06 o132 (consOK (r:=⟨b07,p133⟩) atlas07 o133 nilOK))))) (by decide +kernel)
def row131_1 : List Row := [⟨b13,p129⟩,⟨b14,p130⟩,⟨b15,p131⟩,⟨b16,p132⟩,⟨b17,p133⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check131_1 : Done 3113510400 310 13 131 1 :=
  finish (rs:=row131_1) (by decide) (by decide) (consOK (r:=⟨b13,p129⟩) atlas13 o129 (consOK (r:=⟨b14,p130⟩) atlas14 o130 (consOK (r:=⟨b15,p131⟩) atlas15 o131 (consOK (r:=⟨b16,p132⟩) atlas16 o132 (consOK (r:=⟨b17,p133⟩) atlas17 o133 nilOK))))) (by decide +kernel)
def row132_0 : List Row := [⟨b03,p130⟩,⟨b04,p131⟩,⟨b05,p132⟩,⟨b06,p133⟩,⟨b07,p134⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check132_0 : Done 3113510400 310 13 132 0 :=
  finish (rs:=row132_0) (by decide) (by decide) (consOK (r:=⟨b03,p130⟩) atlas03 o130 (consOK (r:=⟨b04,p131⟩) atlas04 o131 (consOK (r:=⟨b05,p132⟩) atlas05 o132 (consOK (r:=⟨b06,p133⟩) atlas06 o133 (consOK (r:=⟨b07,p134⟩) atlas07 o134 nilOK))))) (by decide +kernel)
def row132_1 : List Row := [⟨b13,p130⟩,⟨b14,p131⟩,⟨b15,p132⟩,⟨b16,p133⟩,⟨b17,p134⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check132_1 : Done 3113510400 310 13 132 1 :=
  finish (rs:=row132_1) (by decide) (by decide) (consOK (r:=⟨b13,p130⟩) atlas13 o130 (consOK (r:=⟨b14,p131⟩) atlas14 o131 (consOK (r:=⟨b15,p132⟩) atlas15 o132 (consOK (r:=⟨b16,p133⟩) atlas16 o133 (consOK (r:=⟨b17,p134⟩) atlas17 o134 nilOK))))) (by decide +kernel)
def row133_0 : List Row := [⟨b03,p131⟩,⟨b04,p132⟩,⟨b05,p133⟩,⟨b06,p134⟩,⟨b07,p135⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check133_0 : Done 3113510400 310 13 133 0 :=
  finish (rs:=row133_0) (by decide) (by decide) (consOK (r:=⟨b03,p131⟩) atlas03 o131 (consOK (r:=⟨b04,p132⟩) atlas04 o132 (consOK (r:=⟨b05,p133⟩) atlas05 o133 (consOK (r:=⟨b06,p134⟩) atlas06 o134 (consOK (r:=⟨b07,p135⟩) atlas07 o135 nilOK))))) (by decide +kernel)
def row133_1 : List Row := [⟨b13,p131⟩,⟨b14,p132⟩,⟨b15,p133⟩,⟨b16,p134⟩,⟨b17,p135⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check133_1 : Done 3113510400 310 13 133 1 :=
  finish (rs:=row133_1) (by decide) (by decide) (consOK (r:=⟨b13,p131⟩) atlas13 o131 (consOK (r:=⟨b14,p132⟩) atlas14 o132 (consOK (r:=⟨b15,p133⟩) atlas15 o133 (consOK (r:=⟨b16,p134⟩) atlas16 o134 (consOK (r:=⟨b17,p135⟩) atlas17 o135 nilOK))))) (by decide +kernel)
def row134_0 : List Row := [⟨b03,p132⟩,⟨b04,p133⟩,⟨b05,p134⟩,⟨b06,p135⟩,⟨b07,p136⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check134_0 : Done 3113510400 310 13 134 0 :=
  finish (rs:=row134_0) (by decide) (by decide) (consOK (r:=⟨b03,p132⟩) atlas03 o132 (consOK (r:=⟨b04,p133⟩) atlas04 o133 (consOK (r:=⟨b05,p134⟩) atlas05 o134 (consOK (r:=⟨b06,p135⟩) atlas06 o135 (consOK (r:=⟨b07,p136⟩) atlas07 o136 nilOK))))) (by decide +kernel)
def row134_1 : List Row := [⟨b13,p132⟩,⟨b14,p133⟩,⟨b15,p134⟩,⟨b16,p135⟩,⟨b17,p136⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check134_1 : Done 3113510400 310 13 134 1 :=
  finish (rs:=row134_1) (by decide) (by decide) (consOK (r:=⟨b13,p132⟩) atlas13 o132 (consOK (r:=⟨b14,p133⟩) atlas14 o133 (consOK (r:=⟨b15,p134⟩) atlas15 o134 (consOK (r:=⟨b16,p135⟩) atlas16 o135 (consOK (r:=⟨b17,p136⟩) atlas17 o136 nilOK))))) (by decide +kernel)
def row135_0 : List Row := [⟨b03,p133⟩,⟨b04,p134⟩,⟨b05,p135⟩,⟨b06,p136⟩,⟨b07,p137⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check135_0 : Done 3113510400 310 13 135 0 :=
  finish (rs:=row135_0) (by decide) (by decide) (consOK (r:=⟨b03,p133⟩) atlas03 o133 (consOK (r:=⟨b04,p134⟩) atlas04 o134 (consOK (r:=⟨b05,p135⟩) atlas05 o135 (consOK (r:=⟨b06,p136⟩) atlas06 o136 (consOK (r:=⟨b07,p137⟩) atlas07 o137 nilOK))))) (by decide +kernel)
def row135_1 : List Row := [⟨b13,p133⟩,⟨b14,p134⟩,⟨b15,p135⟩,⟨b16,p136⟩,⟨b17,p137⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check135_1 : Done 3113510400 310 13 135 1 :=
  finish (rs:=row135_1) (by decide) (by decide) (consOK (r:=⟨b13,p133⟩) atlas13 o133 (consOK (r:=⟨b14,p134⟩) atlas14 o134 (consOK (r:=⟨b15,p135⟩) atlas15 o135 (consOK (r:=⟨b16,p136⟩) atlas16 o136 (consOK (r:=⟨b17,p137⟩) atlas17 o137 nilOK))))) (by decide +kernel)
def row136_0 : List Row := [⟨b03,p134⟩,⟨b04,p135⟩,⟨b05,p136⟩,⟨b06,p137⟩,⟨b07,p138⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check136_0 : Done 3113510400 310 13 136 0 :=
  finish (rs:=row136_0) (by decide) (by decide) (consOK (r:=⟨b03,p134⟩) atlas03 o134 (consOK (r:=⟨b04,p135⟩) atlas04 o135 (consOK (r:=⟨b05,p136⟩) atlas05 o136 (consOK (r:=⟨b06,p137⟩) atlas06 o137 (consOK (r:=⟨b07,p138⟩) atlas07 o138 nilOK))))) (by decide +kernel)
def row136_1 : List Row := [⟨b13,p134⟩,⟨b14,p135⟩,⟨b15,p136⟩,⟨b16,p137⟩,⟨b17,p138⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check136_1 : Done 3113510400 310 13 136 1 :=
  finish (rs:=row136_1) (by decide) (by decide) (consOK (r:=⟨b13,p134⟩) atlas13 o134 (consOK (r:=⟨b14,p135⟩) atlas14 o135 (consOK (r:=⟨b15,p136⟩) atlas15 o136 (consOK (r:=⟨b16,p137⟩) atlas16 o137 (consOK (r:=⟨b17,p138⟩) atlas17 o138 nilOK))))) (by decide +kernel)
def row137_0 : List Row := [⟨b03,p135⟩,⟨b04,p136⟩,⟨b05,p137⟩,⟨b06,p138⟩,⟨b07,p139⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check137_0 : Done 3113510400 310 13 137 0 :=
  finish (rs:=row137_0) (by decide) (by decide) (consOK (r:=⟨b03,p135⟩) atlas03 o135 (consOK (r:=⟨b04,p136⟩) atlas04 o136 (consOK (r:=⟨b05,p137⟩) atlas05 o137 (consOK (r:=⟨b06,p138⟩) atlas06 o138 (consOK (r:=⟨b07,p139⟩) atlas07 o139 nilOK))))) (by decide +kernel)
def row137_1 : List Row := [⟨b13,p135⟩,⟨b14,p136⟩,⟨b15,p137⟩,⟨b16,p138⟩,⟨b17,p139⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check137_1 : Done 3113510400 310 13 137 1 :=
  finish (rs:=row137_1) (by decide) (by decide) (consOK (r:=⟨b13,p135⟩) atlas13 o135 (consOK (r:=⟨b14,p136⟩) atlas14 o136 (consOK (r:=⟨b15,p137⟩) atlas15 o137 (consOK (r:=⟨b16,p138⟩) atlas16 o138 (consOK (r:=⟨b17,p139⟩) atlas17 o139 nilOK))))) (by decide +kernel)
def row138_0 : List Row := [⟨b03,p136⟩,⟨b04,p137⟩,⟨b05,p138⟩,⟨b06,p139⟩,⟨b07,p140⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check138_0 : Done 3113510400 310 13 138 0 :=
  finish (rs:=row138_0) (by decide) (by decide) (consOK (r:=⟨b03,p136⟩) atlas03 o136 (consOK (r:=⟨b04,p137⟩) atlas04 o137 (consOK (r:=⟨b05,p138⟩) atlas05 o138 (consOK (r:=⟨b06,p139⟩) atlas06 o139 (consOK (r:=⟨b07,p140⟩) atlas07 o140 nilOK))))) (by decide +kernel)
def row138_1 : List Row := [⟨b13,p136⟩,⟨b14,p137⟩,⟨b15,p138⟩,⟨b16,p139⟩,⟨b17,p140⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check138_1 : Done 3113510400 310 13 138 1 :=
  finish (rs:=row138_1) (by decide) (by decide) (consOK (r:=⟨b13,p136⟩) atlas13 o136 (consOK (r:=⟨b14,p137⟩) atlas14 o137 (consOK (r:=⟨b15,p138⟩) atlas15 o138 (consOK (r:=⟨b16,p139⟩) atlas16 o139 (consOK (r:=⟨b17,p140⟩) atlas17 o140 nilOK))))) (by decide +kernel)
def row139_0 : List Row := [⟨b03,p137⟩,⟨b04,p138⟩,⟨b05,p139⟩,⟨b06,p140⟩,⟨b07,p141⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check139_0 : Done 3113510400 310 13 139 0 :=
  finish (rs:=row139_0) (by decide) (by decide) (consOK (r:=⟨b03,p137⟩) atlas03 o137 (consOK (r:=⟨b04,p138⟩) atlas04 o138 (consOK (r:=⟨b05,p139⟩) atlas05 o139 (consOK (r:=⟨b06,p140⟩) atlas06 o140 (consOK (r:=⟨b07,p141⟩) atlas07 o141 nilOK))))) (by decide +kernel)
def row139_1 : List Row := [⟨b13,p137⟩,⟨b14,p138⟩,⟨b15,p139⟩,⟨b16,p140⟩,⟨b17,p141⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check139_1 : Done 3113510400 310 13 139 1 :=
  finish (rs:=row139_1) (by decide) (by decide) (consOK (r:=⟨b13,p137⟩) atlas13 o137 (consOK (r:=⟨b14,p138⟩) atlas14 o138 (consOK (r:=⟨b15,p139⟩) atlas15 o139 (consOK (r:=⟨b16,p140⟩) atlas16 o140 (consOK (r:=⟨b17,p141⟩) atlas17 o141 nilOK))))) (by decide +kernel)
def row140_0 : List Row := [⟨b03,p138⟩,⟨b04,p139⟩,⟨b05,p140⟩,⟨b06,p141⟩,⟨b07,p142⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check140_0 : Done 3113510400 310 13 140 0 :=
  finish (rs:=row140_0) (by decide) (by decide) (consOK (r:=⟨b03,p138⟩) atlas03 o138 (consOK (r:=⟨b04,p139⟩) atlas04 o139 (consOK (r:=⟨b05,p140⟩) atlas05 o140 (consOK (r:=⟨b06,p141⟩) atlas06 o141 (consOK (r:=⟨b07,p142⟩) atlas07 o142 nilOK))))) (by decide +kernel)
def row140_1 : List Row := [⟨b13,p138⟩,⟨b14,p139⟩,⟨b15,p140⟩,⟨b16,p141⟩,⟨b17,p142⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check140_1 : Done 3113510400 310 13 140 1 :=
  finish (rs:=row140_1) (by decide) (by decide) (consOK (r:=⟨b13,p138⟩) atlas13 o138 (consOK (r:=⟨b14,p139⟩) atlas14 o139 (consOK (r:=⟨b15,p140⟩) atlas15 o140 (consOK (r:=⟨b16,p141⟩) atlas16 o141 (consOK (r:=⟨b17,p142⟩) atlas17 o142 nilOK))))) (by decide +kernel)
def row141_0 : List Row := [⟨b03,p139⟩,⟨b04,p140⟩,⟨b05,p141⟩,⟨b06,p142⟩,⟨b07,p143⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check141_0 : Done 3113510400 310 13 141 0 :=
  finish (rs:=row141_0) (by decide) (by decide) (consOK (r:=⟨b03,p139⟩) atlas03 o139 (consOK (r:=⟨b04,p140⟩) atlas04 o140 (consOK (r:=⟨b05,p141⟩) atlas05 o141 (consOK (r:=⟨b06,p142⟩) atlas06 o142 (consOK (r:=⟨b07,p143⟩) atlas07 o143 nilOK))))) (by decide +kernel)
def row141_1 : List Row := [⟨b13,p139⟩,⟨b14,p140⟩,⟨b15,p141⟩,⟨b16,p142⟩,⟨b17,p143⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check141_1 : Done 3113510400 310 13 141 1 :=
  finish (rs:=row141_1) (by decide) (by decide) (consOK (r:=⟨b13,p139⟩) atlas13 o139 (consOK (r:=⟨b14,p140⟩) atlas14 o140 (consOK (r:=⟨b15,p141⟩) atlas15 o141 (consOK (r:=⟨b16,p142⟩) atlas16 o142 (consOK (r:=⟨b17,p143⟩) atlas17 o143 nilOK))))) (by decide +kernel)
def row142_0 : List Row := [⟨b03,p140⟩,⟨b04,p141⟩,⟨b05,p142⟩,⟨b06,p143⟩,⟨b07,p144⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check142_0 : Done 3113510400 310 13 142 0 :=
  finish (rs:=row142_0) (by decide) (by decide) (consOK (r:=⟨b03,p140⟩) atlas03 o140 (consOK (r:=⟨b04,p141⟩) atlas04 o141 (consOK (r:=⟨b05,p142⟩) atlas05 o142 (consOK (r:=⟨b06,p143⟩) atlas06 o143 (consOK (r:=⟨b07,p144⟩) atlas07 o144 nilOK))))) (by decide +kernel)
def row142_1 : List Row := [⟨b13,p140⟩,⟨b14,p141⟩,⟨b15,p142⟩,⟨b16,p143⟩,⟨b17,p144⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check142_1 : Done 3113510400 310 13 142 1 :=
  finish (rs:=row142_1) (by decide) (by decide) (consOK (r:=⟨b13,p140⟩) atlas13 o140 (consOK (r:=⟨b14,p141⟩) atlas14 o141 (consOK (r:=⟨b15,p142⟩) atlas15 o142 (consOK (r:=⟨b16,p143⟩) atlas16 o143 (consOK (r:=⟨b17,p144⟩) atlas17 o144 nilOK))))) (by decide +kernel)
def row143_0 : List Row := [⟨b03,p141⟩,⟨b04,p142⟩,⟨b05,p143⟩,⟨b06,p144⟩,⟨b07,p145⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check143_0 : Done 3113510400 310 13 143 0 :=
  finish (rs:=row143_0) (by decide) (by decide) (consOK (r:=⟨b03,p141⟩) atlas03 o141 (consOK (r:=⟨b04,p142⟩) atlas04 o142 (consOK (r:=⟨b05,p143⟩) atlas05 o143 (consOK (r:=⟨b06,p144⟩) atlas06 o144 (consOK (r:=⟨b07,p145⟩) atlas07 o145 nilOK))))) (by decide +kernel)
def row143_1 : List Row := [⟨b13,p141⟩,⟨b14,p142⟩,⟨b15,p143⟩,⟨b16,p144⟩,⟨b17,p145⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check143_1 : Done 3113510400 310 13 143 1 :=
  finish (rs:=row143_1) (by decide) (by decide) (consOK (r:=⟨b13,p141⟩) atlas13 o141 (consOK (r:=⟨b14,p142⟩) atlas14 o142 (consOK (r:=⟨b15,p143⟩) atlas15 o143 (consOK (r:=⟨b16,p144⟩) atlas16 o144 (consOK (r:=⟨b17,p145⟩) atlas17 o145 nilOK))))) (by decide +kernel)
def row144_0 : List Row := [⟨b03,p142⟩,⟨b04,p143⟩,⟨b05,p144⟩,⟨b06,p145⟩,⟨b07,p146⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check144_0 : Done 3113510400 310 13 144 0 :=
  finish (rs:=row144_0) (by decide) (by decide) (consOK (r:=⟨b03,p142⟩) atlas03 o142 (consOK (r:=⟨b04,p143⟩) atlas04 o143 (consOK (r:=⟨b05,p144⟩) atlas05 o144 (consOK (r:=⟨b06,p145⟩) atlas06 o145 (consOK (r:=⟨b07,p146⟩) atlas07 o146 nilOK))))) (by decide +kernel)
def row144_1 : List Row := [⟨b13,p142⟩,⟨b14,p143⟩,⟨b15,p144⟩,⟨b16,p145⟩,⟨b17,p146⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check144_1 : Done 3113510400 310 13 144 1 :=
  finish (rs:=row144_1) (by decide) (by decide) (consOK (r:=⟨b13,p142⟩) atlas13 o142 (consOK (r:=⟨b14,p143⟩) atlas14 o143 (consOK (r:=⟨b15,p144⟩) atlas15 o144 (consOK (r:=⟨b16,p145⟩) atlas16 o145 (consOK (r:=⟨b17,p146⟩) atlas17 o146 nilOK))))) (by decide +kernel)
def row145_0 : List Row := [⟨b03,p143⟩,⟨b04,p144⟩,⟨b05,p145⟩,⟨b06,p146⟩,⟨b07,p147⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check145_0 : Done 3113510400 310 13 145 0 :=
  finish (rs:=row145_0) (by decide) (by decide) (consOK (r:=⟨b03,p143⟩) atlas03 o143 (consOK (r:=⟨b04,p144⟩) atlas04 o144 (consOK (r:=⟨b05,p145⟩) atlas05 o145 (consOK (r:=⟨b06,p146⟩) atlas06 o146 (consOK (r:=⟨b07,p147⟩) atlas07 o147 nilOK))))) (by decide +kernel)
def row145_1 : List Row := [⟨b13,p143⟩,⟨b14,p144⟩,⟨b15,p145⟩,⟨b16,p146⟩,⟨b17,p147⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check145_1 : Done 3113510400 310 13 145 1 :=
  finish (rs:=row145_1) (by decide) (by decide) (consOK (r:=⟨b13,p143⟩) atlas13 o143 (consOK (r:=⟨b14,p144⟩) atlas14 o144 (consOK (r:=⟨b15,p145⟩) atlas15 o145 (consOK (r:=⟨b16,p146⟩) atlas16 o146 (consOK (r:=⟨b17,p147⟩) atlas17 o147 nilOK))))) (by decide +kernel)
def row146_0 : List Row := [⟨b03,p144⟩,⟨b04,p145⟩,⟨b05,p146⟩,⟨b06,p147⟩,⟨b07,p148⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check146_0 : Done 3113510400 310 13 146 0 :=
  finish (rs:=row146_0) (by decide) (by decide) (consOK (r:=⟨b03,p144⟩) atlas03 o144 (consOK (r:=⟨b04,p145⟩) atlas04 o145 (consOK (r:=⟨b05,p146⟩) atlas05 o146 (consOK (r:=⟨b06,p147⟩) atlas06 o147 (consOK (r:=⟨b07,p148⟩) atlas07 o148 nilOK))))) (by decide +kernel)
def row146_1 : List Row := [⟨b13,p144⟩,⟨b14,p145⟩,⟨b15,p146⟩,⟨b16,p147⟩,⟨b17,p148⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check146_1 : Done 3113510400 310 13 146 1 :=
  finish (rs:=row146_1) (by decide) (by decide) (consOK (r:=⟨b13,p144⟩) atlas13 o144 (consOK (r:=⟨b14,p145⟩) atlas14 o145 (consOK (r:=⟨b15,p146⟩) atlas15 o146 (consOK (r:=⟨b16,p147⟩) atlas16 o147 (consOK (r:=⟨b17,p148⟩) atlas17 o148 nilOK))))) (by decide +kernel)
def row147_0 : List Row := [⟨b03,p145⟩,⟨b04,p146⟩,⟨b05,p147⟩,⟨b06,p148⟩,⟨b07,p149⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check147_0 : Done 3113510400 310 13 147 0 :=
  finish (rs:=row147_0) (by decide) (by decide) (consOK (r:=⟨b03,p145⟩) atlas03 o145 (consOK (r:=⟨b04,p146⟩) atlas04 o146 (consOK (r:=⟨b05,p147⟩) atlas05 o147 (consOK (r:=⟨b06,p148⟩) atlas06 o148 (consOK (r:=⟨b07,p149⟩) atlas07 o149 nilOK))))) (by decide +kernel)
def row147_1 : List Row := [⟨b13,p145⟩,⟨b14,p146⟩,⟨b15,p147⟩,⟨b16,p148⟩,⟨b17,p149⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check147_1 : Done 3113510400 310 13 147 1 :=
  finish (rs:=row147_1) (by decide) (by decide) (consOK (r:=⟨b13,p145⟩) atlas13 o145 (consOK (r:=⟨b14,p146⟩) atlas14 o146 (consOK (r:=⟨b15,p147⟩) atlas15 o147 (consOK (r:=⟨b16,p148⟩) atlas16 o148 (consOK (r:=⟨b17,p149⟩) atlas17 o149 nilOK))))) (by decide +kernel)
def row148_0 : List Row := [⟨b03,p146⟩,⟨b04,p147⟩,⟨b05,p148⟩,⟨b06,p149⟩,⟨b07,p150⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check148_0 : Done 3113510400 310 13 148 0 :=
  finish (rs:=row148_0) (by decide) (by decide) (consOK (r:=⟨b03,p146⟩) atlas03 o146 (consOK (r:=⟨b04,p147⟩) atlas04 o147 (consOK (r:=⟨b05,p148⟩) atlas05 o148 (consOK (r:=⟨b06,p149⟩) atlas06 o149 (consOK (r:=⟨b07,p150⟩) atlas07 o150 nilOK))))) (by decide +kernel)
def row148_1 : List Row := [⟨b13,p146⟩,⟨b14,p147⟩,⟨b15,p148⟩,⟨b16,p149⟩,⟨b17,p150⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check148_1 : Done 3113510400 310 13 148 1 :=
  finish (rs:=row148_1) (by decide) (by decide) (consOK (r:=⟨b13,p146⟩) atlas13 o146 (consOK (r:=⟨b14,p147⟩) atlas14 o147 (consOK (r:=⟨b15,p148⟩) atlas15 o148 (consOK (r:=⟨b16,p149⟩) atlas16 o149 (consOK (r:=⟨b17,p150⟩) atlas17 o150 nilOK))))) (by decide +kernel)
def row149_0 : List Row := [⟨b03,p147⟩,⟨b04,p148⟩,⟨b05,p149⟩,⟨b06,p150⟩,⟨b07,p151⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check149_0 : Done 3113510400 310 13 149 0 :=
  finish (rs:=row149_0) (by decide) (by decide) (consOK (r:=⟨b03,p147⟩) atlas03 o147 (consOK (r:=⟨b04,p148⟩) atlas04 o148 (consOK (r:=⟨b05,p149⟩) atlas05 o149 (consOK (r:=⟨b06,p150⟩) atlas06 o150 (consOK (r:=⟨b07,p151⟩) atlas07 o151 nilOK))))) (by decide +kernel)
def row149_1 : List Row := [⟨b13,p147⟩,⟨b14,p148⟩,⟨b15,p149⟩,⟨b16,p150⟩,⟨b17,p151⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check149_1 : Done 3113510400 310 13 149 1 :=
  finish (rs:=row149_1) (by decide) (by decide) (consOK (r:=⟨b13,p147⟩) atlas13 o147 (consOK (r:=⟨b14,p148⟩) atlas14 o148 (consOK (r:=⟨b15,p149⟩) atlas15 o149 (consOK (r:=⟨b16,p150⟩) atlas16 o150 (consOK (r:=⟨b17,p151⟩) atlas17 o151 nilOK))))) (by decide +kernel)
def row150_0 : List Row := [⟨b03,p148⟩,⟨b04,p149⟩,⟨b05,p150⟩,⟨b06,p151⟩,⟨b07,p152⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check150_0 : Done 3113510400 310 13 150 0 :=
  finish (rs:=row150_0) (by decide) (by decide) (consOK (r:=⟨b03,p148⟩) atlas03 o148 (consOK (r:=⟨b04,p149⟩) atlas04 o149 (consOK (r:=⟨b05,p150⟩) atlas05 o150 (consOK (r:=⟨b06,p151⟩) atlas06 o151 (consOK (r:=⟨b07,p152⟩) atlas07 o152 nilOK))))) (by decide +kernel)
def row150_1 : List Row := [⟨b13,p148⟩,⟨b14,p149⟩,⟨b15,p150⟩,⟨b16,p151⟩,⟨b17,p152⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check150_1 : Done 3113510400 310 13 150 1 :=
  finish (rs:=row150_1) (by decide) (by decide) (consOK (r:=⟨b13,p148⟩) atlas13 o148 (consOK (r:=⟨b14,p149⟩) atlas14 o149 (consOK (r:=⟨b15,p150⟩) atlas15 o150 (consOK (r:=⟨b16,p151⟩) atlas16 o151 (consOK (r:=⟨b17,p152⟩) atlas17 o152 nilOK))))) (by decide +kernel)
def row151_0 : List Row := [⟨b03,p149⟩,⟨b04,p150⟩,⟨b05,p151⟩,⟨b06,p152⟩,⟨b07,p153⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check151_0 : Done 3113510400 310 13 151 0 :=
  finish (rs:=row151_0) (by decide) (by decide) (consOK (r:=⟨b03,p149⟩) atlas03 o149 (consOK (r:=⟨b04,p150⟩) atlas04 o150 (consOK (r:=⟨b05,p151⟩) atlas05 o151 (consOK (r:=⟨b06,p152⟩) atlas06 o152 (consOK (r:=⟨b07,p153⟩) atlas07 o153 nilOK))))) (by decide +kernel)
def row151_1 : List Row := [⟨b13,p149⟩,⟨b14,p150⟩,⟨b15,p151⟩,⟨b16,p152⟩,⟨b17,p153⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check151_1 : Done 3113510400 310 13 151 1 :=
  finish (rs:=row151_1) (by decide) (by decide) (consOK (r:=⟨b13,p149⟩) atlas13 o149 (consOK (r:=⟨b14,p150⟩) atlas14 o150 (consOK (r:=⟨b15,p151⟩) atlas15 o151 (consOK (r:=⟨b16,p152⟩) atlas16 o152 (consOK (r:=⟨b17,p153⟩) atlas17 o153 nilOK))))) (by decide +kernel)
def row152_0 : List Row := [⟨b03,p150⟩,⟨b04,p151⟩,⟨b05,p152⟩,⟨b06,p153⟩,⟨b07,p154⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check152_0 : Done 3113510400 310 13 152 0 :=
  finish (rs:=row152_0) (by decide) (by decide) (consOK (r:=⟨b03,p150⟩) atlas03 o150 (consOK (r:=⟨b04,p151⟩) atlas04 o151 (consOK (r:=⟨b05,p152⟩) atlas05 o152 (consOK (r:=⟨b06,p153⟩) atlas06 o153 (consOK (r:=⟨b07,p154⟩) atlas07 o154 nilOK))))) (by decide +kernel)
def row152_1 : List Row := [⟨b13,p150⟩,⟨b14,p151⟩,⟨b15,p152⟩,⟨b16,p153⟩,⟨b17,p154⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check152_1 : Done 3113510400 310 13 152 1 :=
  finish (rs:=row152_1) (by decide) (by decide) (consOK (r:=⟨b13,p150⟩) atlas13 o150 (consOK (r:=⟨b14,p151⟩) atlas14 o151 (consOK (r:=⟨b15,p152⟩) atlas15 o152 (consOK (r:=⟨b16,p153⟩) atlas16 o153 (consOK (r:=⟨b17,p154⟩) atlas17 o154 nilOK))))) (by decide +kernel)
def row153_0 : List Row := [⟨b03,p151⟩,⟨b04,p152⟩,⟨b05,p153⟩,⟨b06,p154⟩,⟨b07,p155⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check153_0 : Done 3113510400 310 13 153 0 :=
  finish (rs:=row153_0) (by decide) (by decide) (consOK (r:=⟨b03,p151⟩) atlas03 o151 (consOK (r:=⟨b04,p152⟩) atlas04 o152 (consOK (r:=⟨b05,p153⟩) atlas05 o153 (consOK (r:=⟨b06,p154⟩) atlas06 o154 (consOK (r:=⟨b07,p155⟩) atlas07 o155 nilOK))))) (by decide +kernel)
def row153_1 : List Row := [⟨b13,p151⟩,⟨b14,p152⟩,⟨b15,p153⟩,⟨b16,p154⟩,⟨b17,p155⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check153_1 : Done 3113510400 310 13 153 1 :=
  finish (rs:=row153_1) (by decide) (by decide) (consOK (r:=⟨b13,p151⟩) atlas13 o151 (consOK (r:=⟨b14,p152⟩) atlas14 o152 (consOK (r:=⟨b15,p153⟩) atlas15 o153 (consOK (r:=⟨b16,p154⟩) atlas16 o154 (consOK (r:=⟨b17,p155⟩) atlas17 o155 nilOK))))) (by decide +kernel)
def row154_0 : List Row := [⟨b03,p152⟩,⟨b04,p153⟩,⟨b05,p154⟩,⟨b06,p155⟩,⟨b07,p156⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check154_0 : Done 3113510400 310 13 154 0 :=
  finish (rs:=row154_0) (by decide) (by decide) (consOK (r:=⟨b03,p152⟩) atlas03 o152 (consOK (r:=⟨b04,p153⟩) atlas04 o153 (consOK (r:=⟨b05,p154⟩) atlas05 o154 (consOK (r:=⟨b06,p155⟩) atlas06 o155 (consOK (r:=⟨b07,p156⟩) atlas07 o156 nilOK))))) (by decide +kernel)
def row154_1 : List Row := [⟨b13,p152⟩,⟨b14,p153⟩,⟨b15,p154⟩,⟨b16,p155⟩,⟨b17,p156⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check154_1 : Done 3113510400 310 13 154 1 :=
  finish (rs:=row154_1) (by decide) (by decide) (consOK (r:=⟨b13,p152⟩) atlas13 o152 (consOK (r:=⟨b14,p153⟩) atlas14 o153 (consOK (r:=⟨b15,p154⟩) atlas15 o154 (consOK (r:=⟨b16,p155⟩) atlas16 o155 (consOK (r:=⟨b17,p156⟩) atlas17 o156 nilOK))))) (by decide +kernel)
def row155_0 : List Row := [⟨b03,p153⟩,⟨b04,p154⟩,⟨b05,p155⟩,⟨b06,p156⟩,⟨b07,p157⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check155_0 : Done 3113510400 310 13 155 0 :=
  finish (rs:=row155_0) (by decide) (by decide) (consOK (r:=⟨b03,p153⟩) atlas03 o153 (consOK (r:=⟨b04,p154⟩) atlas04 o154 (consOK (r:=⟨b05,p155⟩) atlas05 o155 (consOK (r:=⟨b06,p156⟩) atlas06 o156 (consOK (r:=⟨b07,p157⟩) atlas07 o157 nilOK))))) (by decide +kernel)
def row155_1 : List Row := [⟨b13,p153⟩,⟨b14,p154⟩,⟨b15,p155⟩,⟨b16,p156⟩,⟨b17,p157⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check155_1 : Done 3113510400 310 13 155 1 :=
  finish (rs:=row155_1) (by decide) (by decide) (consOK (r:=⟨b13,p153⟩) atlas13 o153 (consOK (r:=⟨b14,p154⟩) atlas14 o154 (consOK (r:=⟨b15,p155⟩) atlas15 o155 (consOK (r:=⟨b16,p156⟩) atlas16 o156 (consOK (r:=⟨b17,p157⟩) atlas17 o157 nilOK))))) (by decide +kernel)
def row156_0 : List Row := [⟨b03,p154⟩,⟨b04,p155⟩,⟨b05,p156⟩,⟨b06,p157⟩,⟨b07,p158⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check156_0 : Done 3113510400 310 13 156 0 :=
  finish (rs:=row156_0) (by decide) (by decide) (consOK (r:=⟨b03,p154⟩) atlas03 o154 (consOK (r:=⟨b04,p155⟩) atlas04 o155 (consOK (r:=⟨b05,p156⟩) atlas05 o156 (consOK (r:=⟨b06,p157⟩) atlas06 o157 (consOK (r:=⟨b07,p158⟩) atlas07 o158 nilOK))))) (by decide +kernel)
def row156_1 : List Row := [⟨b13,p154⟩,⟨b14,p155⟩,⟨b15,p156⟩,⟨b16,p157⟩,⟨b17,p158⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check156_1 : Done 3113510400 310 13 156 1 :=
  finish (rs:=row156_1) (by decide) (by decide) (consOK (r:=⟨b13,p154⟩) atlas13 o154 (consOK (r:=⟨b14,p155⟩) atlas14 o155 (consOK (r:=⟨b15,p156⟩) atlas15 o156 (consOK (r:=⟨b16,p157⟩) atlas16 o157 (consOK (r:=⟨b17,p158⟩) atlas17 o158 nilOK))))) (by decide +kernel)
def row157_0 : List Row := [⟨b03,p155⟩,⟨b04,p156⟩,⟨b05,p157⟩,⟨b06,p158⟩,⟨b07,p159⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check157_0 : Done 3113510400 310 13 157 0 :=
  finish (rs:=row157_0) (by decide) (by decide) (consOK (r:=⟨b03,p155⟩) atlas03 o155 (consOK (r:=⟨b04,p156⟩) atlas04 o156 (consOK (r:=⟨b05,p157⟩) atlas05 o157 (consOK (r:=⟨b06,p158⟩) atlas06 o158 (consOK (r:=⟨b07,p159⟩) atlas07 o159 nilOK))))) (by decide +kernel)
def row157_1 : List Row := [⟨b13,p155⟩,⟨b14,p156⟩,⟨b15,p157⟩,⟨b16,p158⟩,⟨b17,p159⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check157_1 : Done 3113510400 310 13 157 1 :=
  finish (rs:=row157_1) (by decide) (by decide) (consOK (r:=⟨b13,p155⟩) atlas13 o155 (consOK (r:=⟨b14,p156⟩) atlas14 o156 (consOK (r:=⟨b15,p157⟩) atlas15 o157 (consOK (r:=⟨b16,p158⟩) atlas16 o158 (consOK (r:=⟨b17,p159⟩) atlas17 o159 nilOK))))) (by decide +kernel)
def row158_0 : List Row := [⟨b03,p156⟩,⟨b04,p157⟩,⟨b05,p158⟩,⟨b06,p159⟩,⟨b07,p160⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check158_0 : Done 3113510400 310 13 158 0 :=
  finish (rs:=row158_0) (by decide) (by decide) (consOK (r:=⟨b03,p156⟩) atlas03 o156 (consOK (r:=⟨b04,p157⟩) atlas04 o157 (consOK (r:=⟨b05,p158⟩) atlas05 o158 (consOK (r:=⟨b06,p159⟩) atlas06 o159 (consOK (r:=⟨b07,p160⟩) atlas07 o160 nilOK))))) (by decide +kernel)
def row158_1 : List Row := [⟨b13,p156⟩,⟨b14,p157⟩,⟨b15,p158⟩,⟨b16,p159⟩,⟨b17,p160⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check158_1 : Done 3113510400 310 13 158 1 :=
  finish (rs:=row158_1) (by decide) (by decide) (consOK (r:=⟨b13,p156⟩) atlas13 o156 (consOK (r:=⟨b14,p157⟩) atlas14 o157 (consOK (r:=⟨b15,p158⟩) atlas15 o158 (consOK (r:=⟨b16,p159⟩) atlas16 o159 (consOK (r:=⟨b17,p160⟩) atlas17 o160 nilOK))))) (by decide +kernel)
def row159_0 : List Row := [⟨b03,p157⟩,⟨b04,p158⟩,⟨b05,p159⟩,⟨b06,p160⟩,⟨b07,p161⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check159_0 : Done 3113510400 310 13 159 0 :=
  finish (rs:=row159_0) (by decide) (by decide) (consOK (r:=⟨b03,p157⟩) atlas03 o157 (consOK (r:=⟨b04,p158⟩) atlas04 o158 (consOK (r:=⟨b05,p159⟩) atlas05 o159 (consOK (r:=⟨b06,p160⟩) atlas06 o160 (consOK (r:=⟨b07,p161⟩) atlas07 o161 nilOK))))) (by decide +kernel)
def row159_1 : List Row := [⟨b13,p157⟩,⟨b14,p158⟩,⟨b15,p159⟩,⟨b16,p160⟩,⟨b17,p161⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check159_1 : Done 3113510400 310 13 159 1 :=
  finish (rs:=row159_1) (by decide) (by decide) (consOK (r:=⟨b13,p157⟩) atlas13 o157 (consOK (r:=⟨b14,p158⟩) atlas14 o158 (consOK (r:=⟨b15,p159⟩) atlas15 o159 (consOK (r:=⟨b16,p160⟩) atlas16 o160 (consOK (r:=⟨b17,p161⟩) atlas17 o161 nilOK))))) (by decide +kernel)
def row160_0 : List Row := [⟨b03,p158⟩,⟨b04,p159⟩,⟨b05,p160⟩,⟨b06,p161⟩,⟨b07,p162⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check160_0 : Done 3113510400 310 13 160 0 :=
  finish (rs:=row160_0) (by decide) (by decide) (consOK (r:=⟨b03,p158⟩) atlas03 o158 (consOK (r:=⟨b04,p159⟩) atlas04 o159 (consOK (r:=⟨b05,p160⟩) atlas05 o160 (consOK (r:=⟨b06,p161⟩) atlas06 o161 (consOK (r:=⟨b07,p162⟩) atlas07 o162 nilOK))))) (by decide +kernel)
def row160_1 : List Row := [⟨b13,p158⟩,⟨b14,p159⟩,⟨b15,p160⟩,⟨b16,p161⟩,⟨b17,p162⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check160_1 : Done 3113510400 310 13 160 1 :=
  finish (rs:=row160_1) (by decide) (by decide) (consOK (r:=⟨b13,p158⟩) atlas13 o158 (consOK (r:=⟨b14,p159⟩) atlas14 o159 (consOK (r:=⟨b15,p160⟩) atlas15 o160 (consOK (r:=⟨b16,p161⟩) atlas16 o161 (consOK (r:=⟨b17,p162⟩) atlas17 o162 nilOK))))) (by decide +kernel)
def row161_0 : List Row := [⟨b03,p159⟩,⟨b04,p160⟩,⟨b05,p161⟩,⟨b06,p162⟩,⟨b07,p163⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check161_0 : Done 3113510400 310 13 161 0 :=
  finish (rs:=row161_0) (by decide) (by decide) (consOK (r:=⟨b03,p159⟩) atlas03 o159 (consOK (r:=⟨b04,p160⟩) atlas04 o160 (consOK (r:=⟨b05,p161⟩) atlas05 o161 (consOK (r:=⟨b06,p162⟩) atlas06 o162 (consOK (r:=⟨b07,p163⟩) atlas07 o163 nilOK))))) (by decide +kernel)
def row161_1 : List Row := [⟨b13,p159⟩,⟨b14,p160⟩,⟨b15,p161⟩,⟨b16,p162⟩,⟨b17,p163⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check161_1 : Done 3113510400 310 13 161 1 :=
  finish (rs:=row161_1) (by decide) (by decide) (consOK (r:=⟨b13,p159⟩) atlas13 o159 (consOK (r:=⟨b14,p160⟩) atlas14 o160 (consOK (r:=⟨b15,p161⟩) atlas15 o161 (consOK (r:=⟨b16,p162⟩) atlas16 o162 (consOK (r:=⟨b17,p163⟩) atlas17 o163 nilOK))))) (by decide +kernel)
def row162_0 : List Row := [⟨b03,p160⟩,⟨b04,p161⟩,⟨b05,p162⟩,⟨b06,p163⟩,⟨b07,p164⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check162_0 : Done 3113510400 310 13 162 0 :=
  finish (rs:=row162_0) (by decide) (by decide) (consOK (r:=⟨b03,p160⟩) atlas03 o160 (consOK (r:=⟨b04,p161⟩) atlas04 o161 (consOK (r:=⟨b05,p162⟩) atlas05 o162 (consOK (r:=⟨b06,p163⟩) atlas06 o163 (consOK (r:=⟨b07,p164⟩) atlas07 o164 nilOK))))) (by decide +kernel)
def row162_1 : List Row := [⟨b13,p160⟩,⟨b14,p161⟩,⟨b15,p162⟩,⟨b16,p163⟩,⟨b17,p164⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check162_1 : Done 3113510400 310 13 162 1 :=
  finish (rs:=row162_1) (by decide) (by decide) (consOK (r:=⟨b13,p160⟩) atlas13 o160 (consOK (r:=⟨b14,p161⟩) atlas14 o161 (consOK (r:=⟨b15,p162⟩) atlas15 o162 (consOK (r:=⟨b16,p163⟩) atlas16 o163 (consOK (r:=⟨b17,p164⟩) atlas17 o164 nilOK))))) (by decide +kernel)
def row163_0 : List Row := [⟨b03,p161⟩,⟨b04,p162⟩,⟨b05,p163⟩,⟨b06,p164⟩,⟨b07,p165⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check163_0 : Done 3113510400 310 13 163 0 :=
  finish (rs:=row163_0) (by decide) (by decide) (consOK (r:=⟨b03,p161⟩) atlas03 o161 (consOK (r:=⟨b04,p162⟩) atlas04 o162 (consOK (r:=⟨b05,p163⟩) atlas05 o163 (consOK (r:=⟨b06,p164⟩) atlas06 o164 (consOK (r:=⟨b07,p165⟩) atlas07 o165 nilOK))))) (by decide +kernel)
def row163_1 : List Row := [⟨b13,p161⟩,⟨b14,p162⟩,⟨b15,p163⟩,⟨b16,p164⟩,⟨b17,p165⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check163_1 : Done 3113510400 310 13 163 1 :=
  finish (rs:=row163_1) (by decide) (by decide) (consOK (r:=⟨b13,p161⟩) atlas13 o161 (consOK (r:=⟨b14,p162⟩) atlas14 o162 (consOK (r:=⟨b15,p163⟩) atlas15 o163 (consOK (r:=⟨b16,p164⟩) atlas16 o164 (consOK (r:=⟨b17,p165⟩) atlas17 o165 nilOK))))) (by decide +kernel)
def row164_0 : List Row := [⟨b03,p162⟩,⟨b04,p163⟩,⟨b05,p164⟩,⟨b06,p165⟩,⟨b07,p166⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check164_0 : Done 3113510400 310 13 164 0 :=
  finish (rs:=row164_0) (by decide) (by decide) (consOK (r:=⟨b03,p162⟩) atlas03 o162 (consOK (r:=⟨b04,p163⟩) atlas04 o163 (consOK (r:=⟨b05,p164⟩) atlas05 o164 (consOK (r:=⟨b06,p165⟩) atlas06 o165 (consOK (r:=⟨b07,p166⟩) atlas07 o166 nilOK))))) (by decide +kernel)
def row164_1 : List Row := [⟨b13,p162⟩,⟨b14,p163⟩,⟨b15,p164⟩,⟨b16,p165⟩,⟨b17,p166⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check164_1 : Done 3113510400 310 13 164 1 :=
  finish (rs:=row164_1) (by decide) (by decide) (consOK (r:=⟨b13,p162⟩) atlas13 o162 (consOK (r:=⟨b14,p163⟩) atlas14 o163 (consOK (r:=⟨b15,p164⟩) atlas15 o164 (consOK (r:=⟨b16,p165⟩) atlas16 o165 (consOK (r:=⟨b17,p166⟩) atlas17 o166 nilOK))))) (by decide +kernel)
def row165_0 : List Row := [⟨b03,p163⟩,⟨b04,p164⟩,⟨b05,p165⟩,⟨b06,p166⟩,⟨b07,p167⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check165_0 : Done 3113510400 310 13 165 0 :=
  finish (rs:=row165_0) (by decide) (by decide) (consOK (r:=⟨b03,p163⟩) atlas03 o163 (consOK (r:=⟨b04,p164⟩) atlas04 o164 (consOK (r:=⟨b05,p165⟩) atlas05 o165 (consOK (r:=⟨b06,p166⟩) atlas06 o166 (consOK (r:=⟨b07,p167⟩) atlas07 o167 nilOK))))) (by decide +kernel)
def row165_1 : List Row := [⟨b13,p163⟩,⟨b14,p164⟩,⟨b15,p165⟩,⟨b16,p166⟩,⟨b17,p167⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check165_1 : Done 3113510400 310 13 165 1 :=
  finish (rs:=row165_1) (by decide) (by decide) (consOK (r:=⟨b13,p163⟩) atlas13 o163 (consOK (r:=⟨b14,p164⟩) atlas14 o164 (consOK (r:=⟨b15,p165⟩) atlas15 o165 (consOK (r:=⟨b16,p166⟩) atlas16 o166 (consOK (r:=⟨b17,p167⟩) atlas17 o167 nilOK))))) (by decide +kernel)
def row166_0 : List Row := [⟨b03,p164⟩,⟨b04,p165⟩,⟨b05,p166⟩,⟨b06,p167⟩,⟨b07,p168⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check166_0 : Done 3113510400 310 13 166 0 :=
  finish (rs:=row166_0) (by decide) (by decide) (consOK (r:=⟨b03,p164⟩) atlas03 o164 (consOK (r:=⟨b04,p165⟩) atlas04 o165 (consOK (r:=⟨b05,p166⟩) atlas05 o166 (consOK (r:=⟨b06,p167⟩) atlas06 o167 (consOK (r:=⟨b07,p168⟩) atlas07 o168 nilOK))))) (by decide +kernel)
def row166_1 : List Row := [⟨b13,p164⟩,⟨b14,p165⟩,⟨b15,p166⟩,⟨b16,p167⟩,⟨b17,p168⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check166_1 : Done 3113510400 310 13 166 1 :=
  finish (rs:=row166_1) (by decide) (by decide) (consOK (r:=⟨b13,p164⟩) atlas13 o164 (consOK (r:=⟨b14,p165⟩) atlas14 o165 (consOK (r:=⟨b15,p166⟩) atlas15 o166 (consOK (r:=⟨b16,p167⟩) atlas16 o167 (consOK (r:=⟨b17,p168⟩) atlas17 o168 nilOK))))) (by decide +kernel)
def row167_0 : List Row := [⟨b03,p165⟩,⟨b04,p166⟩,⟨b05,p167⟩,⟨b06,p168⟩,⟨b07,p169⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check167_0 : Done 3113510400 310 13 167 0 :=
  finish (rs:=row167_0) (by decide) (by decide) (consOK (r:=⟨b03,p165⟩) atlas03 o165 (consOK (r:=⟨b04,p166⟩) atlas04 o166 (consOK (r:=⟨b05,p167⟩) atlas05 o167 (consOK (r:=⟨b06,p168⟩) atlas06 o168 (consOK (r:=⟨b07,p169⟩) atlas07 o169 nilOK))))) (by decide +kernel)
def row167_1 : List Row := [⟨b13,p165⟩,⟨b14,p166⟩,⟨b15,p167⟩,⟨b16,p168⟩,⟨b17,p169⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check167_1 : Done 3113510400 310 13 167 1 :=
  finish (rs:=row167_1) (by decide) (by decide) (consOK (r:=⟨b13,p165⟩) atlas13 o165 (consOK (r:=⟨b14,p166⟩) atlas14 o166 (consOK (r:=⟨b15,p167⟩) atlas15 o167 (consOK (r:=⟨b16,p168⟩) atlas16 o168 (consOK (r:=⟨b17,p169⟩) atlas17 o169 nilOK))))) (by decide +kernel)
def row168_0 : List Row := [⟨b03,p166⟩,⟨b04,p167⟩,⟨b05,p168⟩,⟨b06,p169⟩,⟨b07,p170⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check168_0 : Done 3113510400 310 13 168 0 :=
  finish (rs:=row168_0) (by decide) (by decide) (consOK (r:=⟨b03,p166⟩) atlas03 o166 (consOK (r:=⟨b04,p167⟩) atlas04 o167 (consOK (r:=⟨b05,p168⟩) atlas05 o168 (consOK (r:=⟨b06,p169⟩) atlas06 o169 (consOK (r:=⟨b07,p170⟩) atlas07 o170 nilOK))))) (by decide +kernel)
def row168_1 : List Row := [⟨b13,p166⟩,⟨b14,p167⟩,⟨b15,p168⟩,⟨b16,p169⟩,⟨b17,p170⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check168_1 : Done 3113510400 310 13 168 1 :=
  finish (rs:=row168_1) (by decide) (by decide) (consOK (r:=⟨b13,p166⟩) atlas13 o166 (consOK (r:=⟨b14,p167⟩) atlas14 o167 (consOK (r:=⟨b15,p168⟩) atlas15 o168 (consOK (r:=⟨b16,p169⟩) atlas16 o169 (consOK (r:=⟨b17,p170⟩) atlas17 o170 nilOK))))) (by decide +kernel)
def row169_0 : List Row := [⟨b03,p167⟩,⟨b04,p168⟩,⟨b05,p169⟩,⟨b06,p170⟩,⟨b07,p171⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check169_0 : Done 3113510400 310 13 169 0 :=
  finish (rs:=row169_0) (by decide) (by decide) (consOK (r:=⟨b03,p167⟩) atlas03 o167 (consOK (r:=⟨b04,p168⟩) atlas04 o168 (consOK (r:=⟨b05,p169⟩) atlas05 o169 (consOK (r:=⟨b06,p170⟩) atlas06 o170 (consOK (r:=⟨b07,p171⟩) atlas07 o171 nilOK))))) (by decide +kernel)
def row169_1 : List Row := [⟨b13,p167⟩,⟨b14,p168⟩,⟨b15,p169⟩,⟨b16,p170⟩,⟨b17,p171⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check169_1 : Done 3113510400 310 13 169 1 :=
  finish (rs:=row169_1) (by decide) (by decide) (consOK (r:=⟨b13,p167⟩) atlas13 o167 (consOK (r:=⟨b14,p168⟩) atlas14 o168 (consOK (r:=⟨b15,p169⟩) atlas15 o169 (consOK (r:=⟨b16,p170⟩) atlas16 o170 (consOK (r:=⟨b17,p171⟩) atlas17 o171 nilOK))))) (by decide +kernel)
def row170_0 : List Row := [⟨b03,p168⟩,⟨b04,p169⟩,⟨b05,p170⟩,⟨b06,p171⟩,⟨b07,p172⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check170_0 : Done 3113510400 310 13 170 0 :=
  finish (rs:=row170_0) (by decide) (by decide) (consOK (r:=⟨b03,p168⟩) atlas03 o168 (consOK (r:=⟨b04,p169⟩) atlas04 o169 (consOK (r:=⟨b05,p170⟩) atlas05 o170 (consOK (r:=⟨b06,p171⟩) atlas06 o171 (consOK (r:=⟨b07,p172⟩) atlas07 o172 nilOK))))) (by decide +kernel)
def row170_1 : List Row := [⟨b13,p168⟩,⟨b14,p169⟩,⟨b15,p170⟩,⟨b16,p171⟩,⟨b17,p172⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check170_1 : Done 3113510400 310 13 170 1 :=
  finish (rs:=row170_1) (by decide) (by decide) (consOK (r:=⟨b13,p168⟩) atlas13 o168 (consOK (r:=⟨b14,p169⟩) atlas14 o169 (consOK (r:=⟨b15,p170⟩) atlas15 o170 (consOK (r:=⟨b16,p171⟩) atlas16 o171 (consOK (r:=⟨b17,p172⟩) atlas17 o172 nilOK))))) (by decide +kernel)
def row171_0 : List Row := [⟨b03,p169⟩,⟨b04,p170⟩,⟨b05,p171⟩,⟨b06,p172⟩,⟨b07,p173⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check171_0 : Done 3113510400 310 13 171 0 :=
  finish (rs:=row171_0) (by decide) (by decide) (consOK (r:=⟨b03,p169⟩) atlas03 o169 (consOK (r:=⟨b04,p170⟩) atlas04 o170 (consOK (r:=⟨b05,p171⟩) atlas05 o171 (consOK (r:=⟨b06,p172⟩) atlas06 o172 (consOK (r:=⟨b07,p173⟩) atlas07 o173 nilOK))))) (by decide +kernel)
def row171_1 : List Row := [⟨b13,p169⟩,⟨b14,p170⟩,⟨b15,p171⟩,⟨b16,p172⟩,⟨b17,p173⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check171_1 : Done 3113510400 310 13 171 1 :=
  finish (rs:=row171_1) (by decide) (by decide) (consOK (r:=⟨b13,p169⟩) atlas13 o169 (consOK (r:=⟨b14,p170⟩) atlas14 o170 (consOK (r:=⟨b15,p171⟩) atlas15 o171 (consOK (r:=⟨b16,p172⟩) atlas16 o172 (consOK (r:=⟨b17,p173⟩) atlas17 o173 nilOK))))) (by decide +kernel)
def row172_0 : List Row := [⟨b03,p170⟩,⟨b04,p171⟩,⟨b05,p172⟩,⟨b06,p173⟩,⟨b07,p174⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check172_0 : Done 3113510400 310 13 172 0 :=
  finish (rs:=row172_0) (by decide) (by decide) (consOK (r:=⟨b03,p170⟩) atlas03 o170 (consOK (r:=⟨b04,p171⟩) atlas04 o171 (consOK (r:=⟨b05,p172⟩) atlas05 o172 (consOK (r:=⟨b06,p173⟩) atlas06 o173 (consOK (r:=⟨b07,p174⟩) atlas07 o174 nilOK))))) (by decide +kernel)
def row172_1 : List Row := [⟨b13,p170⟩,⟨b14,p171⟩,⟨b15,p172⟩,⟨b16,p173⟩,⟨b17,p174⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check172_1 : Done 3113510400 310 13 172 1 :=
  finish (rs:=row172_1) (by decide) (by decide) (consOK (r:=⟨b13,p170⟩) atlas13 o170 (consOK (r:=⟨b14,p171⟩) atlas14 o171 (consOK (r:=⟨b15,p172⟩) atlas15 o172 (consOK (r:=⟨b16,p173⟩) atlas16 o173 (consOK (r:=⟨b17,p174⟩) atlas17 o174 nilOK))))) (by decide +kernel)
def row173_0 : List Row := [⟨b03,p171⟩,⟨b04,p172⟩,⟨b05,p173⟩,⟨b06,p174⟩,⟨b07,p175⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check173_0 : Done 3113510400 310 13 173 0 :=
  finish (rs:=row173_0) (by decide) (by decide) (consOK (r:=⟨b03,p171⟩) atlas03 o171 (consOK (r:=⟨b04,p172⟩) atlas04 o172 (consOK (r:=⟨b05,p173⟩) atlas05 o173 (consOK (r:=⟨b06,p174⟩) atlas06 o174 (consOK (r:=⟨b07,p175⟩) atlas07 o175 nilOK))))) (by decide +kernel)
def row173_1 : List Row := [⟨b13,p171⟩,⟨b14,p172⟩,⟨b15,p173⟩,⟨b16,p174⟩,⟨b17,p175⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check173_1 : Done 3113510400 310 13 173 1 :=
  finish (rs:=row173_1) (by decide) (by decide) (consOK (r:=⟨b13,p171⟩) atlas13 o171 (consOK (r:=⟨b14,p172⟩) atlas14 o172 (consOK (r:=⟨b15,p173⟩) atlas15 o173 (consOK (r:=⟨b16,p174⟩) atlas16 o174 (consOK (r:=⟨b17,p175⟩) atlas17 o175 nilOK))))) (by decide +kernel)
def row174_0 : List Row := [⟨b03,p172⟩,⟨b04,p173⟩,⟨b05,p174⟩,⟨b06,p175⟩,⟨b07,p176⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check174_0 : Done 3113510400 310 13 174 0 :=
  finish (rs:=row174_0) (by decide) (by decide) (consOK (r:=⟨b03,p172⟩) atlas03 o172 (consOK (r:=⟨b04,p173⟩) atlas04 o173 (consOK (r:=⟨b05,p174⟩) atlas05 o174 (consOK (r:=⟨b06,p175⟩) atlas06 o175 (consOK (r:=⟨b07,p176⟩) atlas07 o176 nilOK))))) (by decide +kernel)
def row174_1 : List Row := [⟨b13,p172⟩,⟨b14,p173⟩,⟨b15,p174⟩,⟨b16,p175⟩,⟨b17,p176⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check174_1 : Done 3113510400 310 13 174 1 :=
  finish (rs:=row174_1) (by decide) (by decide) (consOK (r:=⟨b13,p172⟩) atlas13 o172 (consOK (r:=⟨b14,p173⟩) atlas14 o173 (consOK (r:=⟨b15,p174⟩) atlas15 o174 (consOK (r:=⟨b16,p175⟩) atlas16 o175 (consOK (r:=⟨b17,p176⟩) atlas17 o176 nilOK))))) (by decide +kernel)
def row175_0 : List Row := [⟨b03,p173⟩,⟨b04,p174⟩,⟨b05,p175⟩,⟨b06,p176⟩,⟨b07,p177⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check175_0 : Done 3113510400 310 13 175 0 :=
  finish (rs:=row175_0) (by decide) (by decide) (consOK (r:=⟨b03,p173⟩) atlas03 o173 (consOK (r:=⟨b04,p174⟩) atlas04 o174 (consOK (r:=⟨b05,p175⟩) atlas05 o175 (consOK (r:=⟨b06,p176⟩) atlas06 o176 (consOK (r:=⟨b07,p177⟩) atlas07 o177 nilOK))))) (by decide +kernel)
def row175_1 : List Row := [⟨b13,p173⟩,⟨b14,p174⟩,⟨b15,p175⟩,⟨b16,p176⟩,⟨b17,p177⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check175_1 : Done 3113510400 310 13 175 1 :=
  finish (rs:=row175_1) (by decide) (by decide) (consOK (r:=⟨b13,p173⟩) atlas13 o173 (consOK (r:=⟨b14,p174⟩) atlas14 o174 (consOK (r:=⟨b15,p175⟩) atlas15 o175 (consOK (r:=⟨b16,p176⟩) atlas16 o176 (consOK (r:=⟨b17,p177⟩) atlas17 o177 nilOK))))) (by decide +kernel)
def row176_0 : List Row := [⟨b03,p174⟩,⟨b04,p175⟩,⟨b05,p176⟩,⟨b06,p177⟩,⟨b07,p178⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check176_0 : Done 3113510400 310 13 176 0 :=
  finish (rs:=row176_0) (by decide) (by decide) (consOK (r:=⟨b03,p174⟩) atlas03 o174 (consOK (r:=⟨b04,p175⟩) atlas04 o175 (consOK (r:=⟨b05,p176⟩) atlas05 o176 (consOK (r:=⟨b06,p177⟩) atlas06 o177 (consOK (r:=⟨b07,p178⟩) atlas07 o178 nilOK))))) (by decide +kernel)
def row176_1 : List Row := [⟨b13,p174⟩,⟨b14,p175⟩,⟨b15,p176⟩,⟨b16,p177⟩,⟨b17,p178⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check176_1 : Done 3113510400 310 13 176 1 :=
  finish (rs:=row176_1) (by decide) (by decide) (consOK (r:=⟨b13,p174⟩) atlas13 o174 (consOK (r:=⟨b14,p175⟩) atlas14 o175 (consOK (r:=⟨b15,p176⟩) atlas15 o176 (consOK (r:=⟨b16,p177⟩) atlas16 o177 (consOK (r:=⟨b17,p178⟩) atlas17 o178 nilOK))))) (by decide +kernel)
def row177_0 : List Row := [⟨b03,p175⟩,⟨b04,p176⟩,⟨b05,p177⟩,⟨b06,p178⟩,⟨b07,p179⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check177_0 : Done 3113510400 310 13 177 0 :=
  finish (rs:=row177_0) (by decide) (by decide) (consOK (r:=⟨b03,p175⟩) atlas03 o175 (consOK (r:=⟨b04,p176⟩) atlas04 o176 (consOK (r:=⟨b05,p177⟩) atlas05 o177 (consOK (r:=⟨b06,p178⟩) atlas06 o178 (consOK (r:=⟨b07,p179⟩) atlas07 o179 nilOK))))) (by decide +kernel)
def row177_1 : List Row := [⟨b13,p175⟩,⟨b14,p176⟩,⟨b15,p177⟩,⟨b16,p178⟩,⟨b17,p179⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check177_1 : Done 3113510400 310 13 177 1 :=
  finish (rs:=row177_1) (by decide) (by decide) (consOK (r:=⟨b13,p175⟩) atlas13 o175 (consOK (r:=⟨b14,p176⟩) atlas14 o176 (consOK (r:=⟨b15,p177⟩) atlas15 o177 (consOK (r:=⟨b16,p178⟩) atlas16 o178 (consOK (r:=⟨b17,p179⟩) atlas17 o179 nilOK))))) (by decide +kernel)
def row178_0 : List Row := [⟨b03,p176⟩,⟨b04,p177⟩,⟨b05,p178⟩,⟨b06,p179⟩,⟨b07,p180⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check178_0 : Done 3113510400 310 13 178 0 :=
  finish (rs:=row178_0) (by decide) (by decide) (consOK (r:=⟨b03,p176⟩) atlas03 o176 (consOK (r:=⟨b04,p177⟩) atlas04 o177 (consOK (r:=⟨b05,p178⟩) atlas05 o178 (consOK (r:=⟨b06,p179⟩) atlas06 o179 (consOK (r:=⟨b07,p180⟩) atlas07 o180 nilOK))))) (by decide +kernel)
def row178_1 : List Row := [⟨b13,p176⟩,⟨b14,p177⟩,⟨b15,p178⟩,⟨b16,p179⟩,⟨b17,p180⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check178_1 : Done 3113510400 310 13 178 1 :=
  finish (rs:=row178_1) (by decide) (by decide) (consOK (r:=⟨b13,p176⟩) atlas13 o176 (consOK (r:=⟨b14,p177⟩) atlas14 o177 (consOK (r:=⟨b15,p178⟩) atlas15 o178 (consOK (r:=⟨b16,p179⟩) atlas16 o179 (consOK (r:=⟨b17,p180⟩) atlas17 o180 nilOK))))) (by decide +kernel)
def row179_0 : List Row := [⟨b03,p177⟩,⟨b04,p178⟩,⟨b05,p179⟩,⟨b06,p180⟩,⟨b07,p181⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check179_0 : Done 3113510400 310 13 179 0 :=
  finish (rs:=row179_0) (by decide) (by decide) (consOK (r:=⟨b03,p177⟩) atlas03 o177 (consOK (r:=⟨b04,p178⟩) atlas04 o178 (consOK (r:=⟨b05,p179⟩) atlas05 o179 (consOK (r:=⟨b06,p180⟩) atlas06 o180 (consOK (r:=⟨b07,p181⟩) atlas07 o181 nilOK))))) (by decide +kernel)
def row179_1 : List Row := [⟨b13,p177⟩,⟨b14,p178⟩,⟨b15,p179⟩,⟨b16,p180⟩,⟨b17,p181⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check179_1 : Done 3113510400 310 13 179 1 :=
  finish (rs:=row179_1) (by decide) (by decide) (consOK (r:=⟨b13,p177⟩) atlas13 o177 (consOK (r:=⟨b14,p178⟩) atlas14 o178 (consOK (r:=⟨b15,p179⟩) atlas15 o179 (consOK (r:=⟨b16,p180⟩) atlas16 o180 (consOK (r:=⟨b17,p181⟩) atlas17 o181 nilOK))))) (by decide +kernel)
def row180_0 : List Row := [⟨b03,p178⟩,⟨b04,p179⟩,⟨b05,p180⟩,⟨b06,p181⟩,⟨b07,p182⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check180_0 : Done 3113510400 310 13 180 0 :=
  finish (rs:=row180_0) (by decide) (by decide) (consOK (r:=⟨b03,p178⟩) atlas03 o178 (consOK (r:=⟨b04,p179⟩) atlas04 o179 (consOK (r:=⟨b05,p180⟩) atlas05 o180 (consOK (r:=⟨b06,p181⟩) atlas06 o181 (consOK (r:=⟨b07,p182⟩) atlas07 o182 nilOK))))) (by decide +kernel)
def row180_1 : List Row := [⟨b13,p178⟩,⟨b14,p179⟩,⟨b15,p180⟩,⟨b16,p181⟩,⟨b17,p182⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check180_1 : Done 3113510400 310 13 180 1 :=
  finish (rs:=row180_1) (by decide) (by decide) (consOK (r:=⟨b13,p178⟩) atlas13 o178 (consOK (r:=⟨b14,p179⟩) atlas14 o179 (consOK (r:=⟨b15,p180⟩) atlas15 o180 (consOK (r:=⟨b16,p181⟩) atlas16 o181 (consOK (r:=⟨b17,p182⟩) atlas17 o182 nilOK))))) (by decide +kernel)
def row181_0 : List Row := [⟨b03,p179⟩,⟨b04,p180⟩,⟨b05,p181⟩,⟨b06,p182⟩,⟨b07,p183⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check181_0 : Done 3113510400 310 13 181 0 :=
  finish (rs:=row181_0) (by decide) (by decide) (consOK (r:=⟨b03,p179⟩) atlas03 o179 (consOK (r:=⟨b04,p180⟩) atlas04 o180 (consOK (r:=⟨b05,p181⟩) atlas05 o181 (consOK (r:=⟨b06,p182⟩) atlas06 o182 (consOK (r:=⟨b07,p183⟩) atlas07 o183 nilOK))))) (by decide +kernel)
def row181_1 : List Row := [⟨b13,p179⟩,⟨b14,p180⟩,⟨b15,p181⟩,⟨b16,p182⟩,⟨b17,p183⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check181_1 : Done 3113510400 310 13 181 1 :=
  finish (rs:=row181_1) (by decide) (by decide) (consOK (r:=⟨b13,p179⟩) atlas13 o179 (consOK (r:=⟨b14,p180⟩) atlas14 o180 (consOK (r:=⟨b15,p181⟩) atlas15 o181 (consOK (r:=⟨b16,p182⟩) atlas16 o182 (consOK (r:=⟨b17,p183⟩) atlas17 o183 nilOK))))) (by decide +kernel)
def row182_0 : List Row := [⟨b03,p180⟩,⟨b04,p181⟩,⟨b05,p182⟩,⟨b06,p183⟩,⟨b07,p184⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check182_0 : Done 3113510400 310 13 182 0 :=
  finish (rs:=row182_0) (by decide) (by decide) (consOK (r:=⟨b03,p180⟩) atlas03 o180 (consOK (r:=⟨b04,p181⟩) atlas04 o181 (consOK (r:=⟨b05,p182⟩) atlas05 o182 (consOK (r:=⟨b06,p183⟩) atlas06 o183 (consOK (r:=⟨b07,p184⟩) atlas07 o184 nilOK))))) (by decide +kernel)
def row182_1 : List Row := [⟨b13,p180⟩,⟨b14,p181⟩,⟨b15,p182⟩,⟨b16,p183⟩,⟨b17,p184⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check182_1 : Done 3113510400 310 13 182 1 :=
  finish (rs:=row182_1) (by decide) (by decide) (consOK (r:=⟨b13,p180⟩) atlas13 o180 (consOK (r:=⟨b14,p181⟩) atlas14 o181 (consOK (r:=⟨b15,p182⟩) atlas15 o182 (consOK (r:=⟨b16,p183⟩) atlas16 o183 (consOK (r:=⟨b17,p184⟩) atlas17 o184 nilOK))))) (by decide +kernel)
def row183_0 : List Row := [⟨b03,p181⟩,⟨b04,p182⟩,⟨b05,p183⟩,⟨b06,p184⟩,⟨b07,p185⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check183_0 : Done 3113510400 310 13 183 0 :=
  finish (rs:=row183_0) (by decide) (by decide) (consOK (r:=⟨b03,p181⟩) atlas03 o181 (consOK (r:=⟨b04,p182⟩) atlas04 o182 (consOK (r:=⟨b05,p183⟩) atlas05 o183 (consOK (r:=⟨b06,p184⟩) atlas06 o184 (consOK (r:=⟨b07,p185⟩) atlas07 o185 nilOK))))) (by decide +kernel)
def row183_1 : List Row := [⟨b13,p181⟩,⟨b14,p182⟩,⟨b15,p183⟩,⟨b16,p184⟩,⟨b17,p185⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check183_1 : Done 3113510400 310 13 183 1 :=
  finish (rs:=row183_1) (by decide) (by decide) (consOK (r:=⟨b13,p181⟩) atlas13 o181 (consOK (r:=⟨b14,p182⟩) atlas14 o182 (consOK (r:=⟨b15,p183⟩) atlas15 o183 (consOK (r:=⟨b16,p184⟩) atlas16 o184 (consOK (r:=⟨b17,p185⟩) atlas17 o185 nilOK))))) (by decide +kernel)
def row184_0 : List Row := [⟨b03,p182⟩,⟨b04,p183⟩,⟨b05,p184⟩,⟨b06,p185⟩,⟨b07,p186⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check184_0 : Done 3113510400 310 13 184 0 :=
  finish (rs:=row184_0) (by decide) (by decide) (consOK (r:=⟨b03,p182⟩) atlas03 o182 (consOK (r:=⟨b04,p183⟩) atlas04 o183 (consOK (r:=⟨b05,p184⟩) atlas05 o184 (consOK (r:=⟨b06,p185⟩) atlas06 o185 (consOK (r:=⟨b07,p186⟩) atlas07 o186 nilOK))))) (by decide +kernel)
def row184_1 : List Row := [⟨b13,p182⟩,⟨b14,p183⟩,⟨b15,p184⟩,⟨b16,p185⟩,⟨b17,p186⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check184_1 : Done 3113510400 310 13 184 1 :=
  finish (rs:=row184_1) (by decide) (by decide) (consOK (r:=⟨b13,p182⟩) atlas13 o182 (consOK (r:=⟨b14,p183⟩) atlas14 o183 (consOK (r:=⟨b15,p184⟩) atlas15 o184 (consOK (r:=⟨b16,p185⟩) atlas16 o185 (consOK (r:=⟨b17,p186⟩) atlas17 o186 nilOK))))) (by decide +kernel)
def row185_0 : List Row := [⟨b03,p183⟩,⟨b04,p184⟩,⟨b05,p185⟩,⟨b06,p186⟩,⟨b07,p187⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check185_0 : Done 3113510400 310 13 185 0 :=
  finish (rs:=row185_0) (by decide) (by decide) (consOK (r:=⟨b03,p183⟩) atlas03 o183 (consOK (r:=⟨b04,p184⟩) atlas04 o184 (consOK (r:=⟨b05,p185⟩) atlas05 o185 (consOK (r:=⟨b06,p186⟩) atlas06 o186 (consOK (r:=⟨b07,p187⟩) atlas07 o187 nilOK))))) (by decide +kernel)
def row185_1 : List Row := [⟨b13,p183⟩,⟨b14,p184⟩,⟨b15,p185⟩,⟨b16,p186⟩,⟨b17,p187⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check185_1 : Done 3113510400 310 13 185 1 :=
  finish (rs:=row185_1) (by decide) (by decide) (consOK (r:=⟨b13,p183⟩) atlas13 o183 (consOK (r:=⟨b14,p184⟩) atlas14 o184 (consOK (r:=⟨b15,p185⟩) atlas15 o185 (consOK (r:=⟨b16,p186⟩) atlas16 o186 (consOK (r:=⟨b17,p187⟩) atlas17 o187 nilOK))))) (by decide +kernel)
def row186_0 : List Row := [⟨b03,p184⟩,⟨b04,p185⟩,⟨b05,p186⟩,⟨b06,p187⟩,⟨b07,p188⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check186_0 : Done 3113510400 310 13 186 0 :=
  finish (rs:=row186_0) (by decide) (by decide) (consOK (r:=⟨b03,p184⟩) atlas03 o184 (consOK (r:=⟨b04,p185⟩) atlas04 o185 (consOK (r:=⟨b05,p186⟩) atlas05 o186 (consOK (r:=⟨b06,p187⟩) atlas06 o187 (consOK (r:=⟨b07,p188⟩) atlas07 o188 nilOK))))) (by decide +kernel)
def row186_1 : List Row := [⟨b13,p184⟩,⟨b14,p185⟩,⟨b15,p186⟩,⟨b16,p187⟩,⟨b17,p188⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check186_1 : Done 3113510400 310 13 186 1 :=
  finish (rs:=row186_1) (by decide) (by decide) (consOK (r:=⟨b13,p184⟩) atlas13 o184 (consOK (r:=⟨b14,p185⟩) atlas14 o185 (consOK (r:=⟨b15,p186⟩) atlas15 o186 (consOK (r:=⟨b16,p187⟩) atlas16 o187 (consOK (r:=⟨b17,p188⟩) atlas17 o188 nilOK))))) (by decide +kernel)
def row187_0 : List Row := [⟨b03,p185⟩,⟨b04,p186⟩,⟨b05,p187⟩,⟨b06,p188⟩,⟨b07,p189⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check187_0 : Done 3113510400 310 13 187 0 :=
  finish (rs:=row187_0) (by decide) (by decide) (consOK (r:=⟨b03,p185⟩) atlas03 o185 (consOK (r:=⟨b04,p186⟩) atlas04 o186 (consOK (r:=⟨b05,p187⟩) atlas05 o187 (consOK (r:=⟨b06,p188⟩) atlas06 o188 (consOK (r:=⟨b07,p189⟩) atlas07 o189 nilOK))))) (by decide +kernel)
def row187_1 : List Row := [⟨b13,p185⟩,⟨b14,p186⟩,⟨b15,p187⟩,⟨b16,p188⟩,⟨b17,p189⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check187_1 : Done 3113510400 310 13 187 1 :=
  finish (rs:=row187_1) (by decide) (by decide) (consOK (r:=⟨b13,p185⟩) atlas13 o185 (consOK (r:=⟨b14,p186⟩) atlas14 o186 (consOK (r:=⟨b15,p187⟩) atlas15 o187 (consOK (r:=⟨b16,p188⟩) atlas16 o188 (consOK (r:=⟨b17,p189⟩) atlas17 o189 nilOK))))) (by decide +kernel)
def row188_0 : List Row := [⟨b03,p186⟩,⟨b04,p187⟩,⟨b05,p188⟩,⟨b06,p189⟩,⟨b07,p190⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check188_0 : Done 3113510400 310 13 188 0 :=
  finish (rs:=row188_0) (by decide) (by decide) (consOK (r:=⟨b03,p186⟩) atlas03 o186 (consOK (r:=⟨b04,p187⟩) atlas04 o187 (consOK (r:=⟨b05,p188⟩) atlas05 o188 (consOK (r:=⟨b06,p189⟩) atlas06 o189 (consOK (r:=⟨b07,p190⟩) atlas07 o190 nilOK))))) (by decide +kernel)
def row188_1 : List Row := [⟨b13,p186⟩,⟨b14,p187⟩,⟨b15,p188⟩,⟨b16,p189⟩,⟨b17,p190⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check188_1 : Done 3113510400 310 13 188 1 :=
  finish (rs:=row188_1) (by decide) (by decide) (consOK (r:=⟨b13,p186⟩) atlas13 o186 (consOK (r:=⟨b14,p187⟩) atlas14 o187 (consOK (r:=⟨b15,p188⟩) atlas15 o188 (consOK (r:=⟨b16,p189⟩) atlas16 o189 (consOK (r:=⟨b17,p190⟩) atlas17 o190 nilOK))))) (by decide +kernel)
def row189_0 : List Row := [⟨b03,p187⟩,⟨b04,p188⟩,⟨b05,p189⟩,⟨b06,p190⟩,⟨b07,p191⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check189_0 : Done 3113510400 310 13 189 0 :=
  finish (rs:=row189_0) (by decide) (by decide) (consOK (r:=⟨b03,p187⟩) atlas03 o187 (consOK (r:=⟨b04,p188⟩) atlas04 o188 (consOK (r:=⟨b05,p189⟩) atlas05 o189 (consOK (r:=⟨b06,p190⟩) atlas06 o190 (consOK (r:=⟨b07,p191⟩) atlas07 o191 nilOK))))) (by decide +kernel)
def row189_1 : List Row := [⟨b13,p187⟩,⟨b14,p188⟩,⟨b15,p189⟩,⟨b16,p190⟩,⟨b17,p191⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check189_1 : Done 3113510400 310 13 189 1 :=
  finish (rs:=row189_1) (by decide) (by decide) (consOK (r:=⟨b13,p187⟩) atlas13 o187 (consOK (r:=⟨b14,p188⟩) atlas14 o188 (consOK (r:=⟨b15,p189⟩) atlas15 o189 (consOK (r:=⟨b16,p190⟩) atlas16 o190 (consOK (r:=⟨b17,p191⟩) atlas17 o191 nilOK))))) (by decide +kernel)
def row190_0 : List Row := [⟨b03,p188⟩,⟨b04,p189⟩,⟨b05,p190⟩,⟨b06,p191⟩,⟨b07,p192⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check190_0 : Done 3113510400 310 13 190 0 :=
  finish (rs:=row190_0) (by decide) (by decide) (consOK (r:=⟨b03,p188⟩) atlas03 o188 (consOK (r:=⟨b04,p189⟩) atlas04 o189 (consOK (r:=⟨b05,p190⟩) atlas05 o190 (consOK (r:=⟨b06,p191⟩) atlas06 o191 (consOK (r:=⟨b07,p192⟩) atlas07 o192 nilOK))))) (by decide +kernel)
def row190_1 : List Row := [⟨b13,p188⟩,⟨b14,p189⟩,⟨b15,p190⟩,⟨b16,p191⟩,⟨b17,p192⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check190_1 : Done 3113510400 310 13 190 1 :=
  finish (rs:=row190_1) (by decide) (by decide) (consOK (r:=⟨b13,p188⟩) atlas13 o188 (consOK (r:=⟨b14,p189⟩) atlas14 o189 (consOK (r:=⟨b15,p190⟩) atlas15 o190 (consOK (r:=⟨b16,p191⟩) atlas16 o191 (consOK (r:=⟨b17,p192⟩) atlas17 o192 nilOK))))) (by decide +kernel)
def row191_0 : List Row := [⟨b03,p189⟩,⟨b04,p190⟩,⟨b05,p191⟩,⟨b06,p192⟩,⟨b07,p193⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check191_0 : Done 3113510400 310 13 191 0 :=
  finish (rs:=row191_0) (by decide) (by decide) (consOK (r:=⟨b03,p189⟩) atlas03 o189 (consOK (r:=⟨b04,p190⟩) atlas04 o190 (consOK (r:=⟨b05,p191⟩) atlas05 o191 (consOK (r:=⟨b06,p192⟩) atlas06 o192 (consOK (r:=⟨b07,p193⟩) atlas07 o193 nilOK))))) (by decide +kernel)
def row191_1 : List Row := [⟨b13,p189⟩,⟨b14,p190⟩,⟨b15,p191⟩,⟨b16,p192⟩,⟨b17,p193⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check191_1 : Done 3113510400 310 13 191 1 :=
  finish (rs:=row191_1) (by decide) (by decide) (consOK (r:=⟨b13,p189⟩) atlas13 o189 (consOK (r:=⟨b14,p190⟩) atlas14 o190 (consOK (r:=⟨b15,p191⟩) atlas15 o191 (consOK (r:=⟨b16,p192⟩) atlas16 o192 (consOK (r:=⟨b17,p193⟩) atlas17 o193 nilOK))))) (by decide +kernel)
def row192_0 : List Row := [⟨b03,p190⟩,⟨b04,p191⟩,⟨b05,p192⟩,⟨b06,p193⟩,⟨b07,p194⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check192_0 : Done 3113510400 310 13 192 0 :=
  finish (rs:=row192_0) (by decide) (by decide) (consOK (r:=⟨b03,p190⟩) atlas03 o190 (consOK (r:=⟨b04,p191⟩) atlas04 o191 (consOK (r:=⟨b05,p192⟩) atlas05 o192 (consOK (r:=⟨b06,p193⟩) atlas06 o193 (consOK (r:=⟨b07,p194⟩) atlas07 o194 nilOK))))) (by decide +kernel)
def row192_1 : List Row := [⟨b13,p190⟩,⟨b14,p191⟩,⟨b15,p192⟩,⟨b16,p193⟩,⟨b17,p194⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check192_1 : Done 3113510400 310 13 192 1 :=
  finish (rs:=row192_1) (by decide) (by decide) (consOK (r:=⟨b13,p190⟩) atlas13 o190 (consOK (r:=⟨b14,p191⟩) atlas14 o191 (consOK (r:=⟨b15,p192⟩) atlas15 o192 (consOK (r:=⟨b16,p193⟩) atlas16 o193 (consOK (r:=⟨b17,p194⟩) atlas17 o194 nilOK))))) (by decide +kernel)
def row193_0 : List Row := [⟨b03,p191⟩,⟨b04,p192⟩,⟨b05,p193⟩,⟨b06,p194⟩,⟨b07,p195⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check193_0 : Done 3113510400 310 13 193 0 :=
  finish (rs:=row193_0) (by decide) (by decide) (consOK (r:=⟨b03,p191⟩) atlas03 o191 (consOK (r:=⟨b04,p192⟩) atlas04 o192 (consOK (r:=⟨b05,p193⟩) atlas05 o193 (consOK (r:=⟨b06,p194⟩) atlas06 o194 (consOK (r:=⟨b07,p195⟩) atlas07 o195 nilOK))))) (by decide +kernel)
def row193_1 : List Row := [⟨b13,p191⟩,⟨b14,p192⟩,⟨b15,p193⟩,⟨b16,p194⟩,⟨b17,p195⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check193_1 : Done 3113510400 310 13 193 1 :=
  finish (rs:=row193_1) (by decide) (by decide) (consOK (r:=⟨b13,p191⟩) atlas13 o191 (consOK (r:=⟨b14,p192⟩) atlas14 o192 (consOK (r:=⟨b15,p193⟩) atlas15 o193 (consOK (r:=⟨b16,p194⟩) atlas16 o194 (consOK (r:=⟨b17,p195⟩) atlas17 o195 nilOK))))) (by decide +kernel)
def row194_0 : List Row := [⟨b03,p192⟩,⟨b04,p193⟩,⟨b05,p194⟩,⟨b06,p195⟩,⟨b07,p196⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check194_0 : Done 3113510400 310 13 194 0 :=
  finish (rs:=row194_0) (by decide) (by decide) (consOK (r:=⟨b03,p192⟩) atlas03 o192 (consOK (r:=⟨b04,p193⟩) atlas04 o193 (consOK (r:=⟨b05,p194⟩) atlas05 o194 (consOK (r:=⟨b06,p195⟩) atlas06 o195 (consOK (r:=⟨b07,p196⟩) atlas07 o196 nilOK))))) (by decide +kernel)
def row194_1 : List Row := [⟨b13,p192⟩,⟨b14,p193⟩,⟨b15,p194⟩,⟨b16,p195⟩,⟨b17,p196⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check194_1 : Done 3113510400 310 13 194 1 :=
  finish (rs:=row194_1) (by decide) (by decide) (consOK (r:=⟨b13,p192⟩) atlas13 o192 (consOK (r:=⟨b14,p193⟩) atlas14 o193 (consOK (r:=⟨b15,p194⟩) atlas15 o194 (consOK (r:=⟨b16,p195⟩) atlas16 o195 (consOK (r:=⟨b17,p196⟩) atlas17 o196 nilOK))))) (by decide +kernel)
def row195_0 : List Row := [⟨b03,p193⟩,⟨b04,p194⟩,⟨b05,p195⟩,⟨b06,p196⟩,⟨b07,p197⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check195_0 : Done 3113510400 310 13 195 0 :=
  finish (rs:=row195_0) (by decide) (by decide) (consOK (r:=⟨b03,p193⟩) atlas03 o193 (consOK (r:=⟨b04,p194⟩) atlas04 o194 (consOK (r:=⟨b05,p195⟩) atlas05 o195 (consOK (r:=⟨b06,p196⟩) atlas06 o196 (consOK (r:=⟨b07,p197⟩) atlas07 o197 nilOK))))) (by decide +kernel)
def row195_1 : List Row := [⟨b13,p193⟩,⟨b14,p194⟩,⟨b15,p195⟩,⟨b16,p196⟩,⟨b17,p197⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check195_1 : Done 3113510400 310 13 195 1 :=
  finish (rs:=row195_1) (by decide) (by decide) (consOK (r:=⟨b13,p193⟩) atlas13 o193 (consOK (r:=⟨b14,p194⟩) atlas14 o194 (consOK (r:=⟨b15,p195⟩) atlas15 o195 (consOK (r:=⟨b16,p196⟩) atlas16 o196 (consOK (r:=⟨b17,p197⟩) atlas17 o197 nilOK))))) (by decide +kernel)
def row196_0 : List Row := [⟨b03,p194⟩,⟨b04,p195⟩,⟨b05,p196⟩,⟨b06,p197⟩,⟨b07,p198⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check196_0 : Done 3113510400 310 13 196 0 :=
  finish (rs:=row196_0) (by decide) (by decide) (consOK (r:=⟨b03,p194⟩) atlas03 o194 (consOK (r:=⟨b04,p195⟩) atlas04 o195 (consOK (r:=⟨b05,p196⟩) atlas05 o196 (consOK (r:=⟨b06,p197⟩) atlas06 o197 (consOK (r:=⟨b07,p198⟩) atlas07 o198 nilOK))))) (by decide +kernel)
def row196_1 : List Row := [⟨b13,p194⟩,⟨b14,p195⟩,⟨b15,p196⟩,⟨b16,p197⟩,⟨b17,p198⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check196_1 : Done 3113510400 310 13 196 1 :=
  finish (rs:=row196_1) (by decide) (by decide) (consOK (r:=⟨b13,p194⟩) atlas13 o194 (consOK (r:=⟨b14,p195⟩) atlas14 o195 (consOK (r:=⟨b15,p196⟩) atlas15 o196 (consOK (r:=⟨b16,p197⟩) atlas16 o197 (consOK (r:=⟨b17,p198⟩) atlas17 o198 nilOK))))) (by decide +kernel)
def row197_0 : List Row := [⟨b03,p195⟩,⟨b04,p196⟩,⟨b05,p197⟩,⟨b06,p198⟩,⟨b07,p199⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check197_0 : Done 3113510400 310 13 197 0 :=
  finish (rs:=row197_0) (by decide) (by decide) (consOK (r:=⟨b03,p195⟩) atlas03 o195 (consOK (r:=⟨b04,p196⟩) atlas04 o196 (consOK (r:=⟨b05,p197⟩) atlas05 o197 (consOK (r:=⟨b06,p198⟩) atlas06 o198 (consOK (r:=⟨b07,p199⟩) atlas07 o199 nilOK))))) (by decide +kernel)
def row197_1 : List Row := [⟨b13,p195⟩,⟨b14,p196⟩,⟨b15,p197⟩,⟨b16,p198⟩,⟨b17,p199⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check197_1 : Done 3113510400 310 13 197 1 :=
  finish (rs:=row197_1) (by decide) (by decide) (consOK (r:=⟨b13,p195⟩) atlas13 o195 (consOK (r:=⟨b14,p196⟩) atlas14 o196 (consOK (r:=⟨b15,p197⟩) atlas15 o197 (consOK (r:=⟨b16,p198⟩) atlas16 o198 (consOK (r:=⟨b17,p199⟩) atlas17 o199 nilOK))))) (by decide +kernel)
def row198_0 : List Row := [⟨b03,p196⟩,⟨b04,p197⟩,⟨b05,p198⟩,⟨b06,p199⟩,⟨b07,p200⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check198_0 : Done 3113510400 310 13 198 0 :=
  finish (rs:=row198_0) (by decide) (by decide) (consOK (r:=⟨b03,p196⟩) atlas03 o196 (consOK (r:=⟨b04,p197⟩) atlas04 o197 (consOK (r:=⟨b05,p198⟩) atlas05 o198 (consOK (r:=⟨b06,p199⟩) atlas06 o199 (consOK (r:=⟨b07,p200⟩) atlas07 o200 nilOK))))) (by decide +kernel)
def row198_1 : List Row := [⟨b13,p196⟩,⟨b14,p197⟩,⟨b15,p198⟩,⟨b16,p199⟩,⟨b17,p200⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check198_1 : Done 3113510400 310 13 198 1 :=
  finish (rs:=row198_1) (by decide) (by decide) (consOK (r:=⟨b13,p196⟩) atlas13 o196 (consOK (r:=⟨b14,p197⟩) atlas14 o197 (consOK (r:=⟨b15,p198⟩) atlas15 o198 (consOK (r:=⟨b16,p199⟩) atlas16 o199 (consOK (r:=⟨b17,p200⟩) atlas17 o200 nilOK))))) (by decide +kernel)
def row199_0 : List Row := [⟨b03,p197⟩,⟨b04,p198⟩,⟨b05,p199⟩,⟨b06,p200⟩,⟨b07,p201⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check199_0 : Done 3113510400 310 13 199 0 :=
  finish (rs:=row199_0) (by decide) (by decide) (consOK (r:=⟨b03,p197⟩) atlas03 o197 (consOK (r:=⟨b04,p198⟩) atlas04 o198 (consOK (r:=⟨b05,p199⟩) atlas05 o199 (consOK (r:=⟨b06,p200⟩) atlas06 o200 (consOK (r:=⟨b07,p201⟩) atlas07 o201 nilOK))))) (by decide +kernel)
def row199_1 : List Row := [⟨b13,p197⟩,⟨b14,p198⟩,⟨b15,p199⟩,⟨b16,p200⟩,⟨b17,p201⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check199_1 : Done 3113510400 310 13 199 1 :=
  finish (rs:=row199_1) (by decide) (by decide) (consOK (r:=⟨b13,p197⟩) atlas13 o197 (consOK (r:=⟨b14,p198⟩) atlas14 o198 (consOK (r:=⟨b15,p199⟩) atlas15 o199 (consOK (r:=⟨b16,p200⟩) atlas16 o200 (consOK (r:=⟨b17,p201⟩) atlas17 o201 nilOK))))) (by decide +kernel)
def row200_0 : List Row := [⟨b03,p198⟩,⟨b04,p199⟩,⟨b05,p200⟩,⟨b06,p201⟩,⟨b07,p202⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check200_0 : Done 3113510400 310 13 200 0 :=
  finish (rs:=row200_0) (by decide) (by decide) (consOK (r:=⟨b03,p198⟩) atlas03 o198 (consOK (r:=⟨b04,p199⟩) atlas04 o199 (consOK (r:=⟨b05,p200⟩) atlas05 o200 (consOK (r:=⟨b06,p201⟩) atlas06 o201 (consOK (r:=⟨b07,p202⟩) atlas07 o202 nilOK))))) (by decide +kernel)
def row200_1 : List Row := [⟨b13,p198⟩,⟨b14,p199⟩,⟨b15,p200⟩,⟨b16,p201⟩,⟨b17,p202⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check200_1 : Done 3113510400 310 13 200 1 :=
  finish (rs:=row200_1) (by decide) (by decide) (consOK (r:=⟨b13,p198⟩) atlas13 o198 (consOK (r:=⟨b14,p199⟩) atlas14 o199 (consOK (r:=⟨b15,p200⟩) atlas15 o200 (consOK (r:=⟨b16,p201⟩) atlas16 o201 (consOK (r:=⟨b17,p202⟩) atlas17 o202 nilOK))))) (by decide +kernel)
def row201_0 : List Row := [⟨b03,p199⟩,⟨b04,p200⟩,⟨b05,p201⟩,⟨b06,p202⟩,⟨b07,p203⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check201_0 : Done 3113510400 310 13 201 0 :=
  finish (rs:=row201_0) (by decide) (by decide) (consOK (r:=⟨b03,p199⟩) atlas03 o199 (consOK (r:=⟨b04,p200⟩) atlas04 o200 (consOK (r:=⟨b05,p201⟩) atlas05 o201 (consOK (r:=⟨b06,p202⟩) atlas06 o202 (consOK (r:=⟨b07,p203⟩) atlas07 o203 nilOK))))) (by decide +kernel)
def row201_1 : List Row := [⟨b13,p199⟩,⟨b14,p200⟩,⟨b15,p201⟩,⟨b16,p202⟩,⟨b17,p203⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check201_1 : Done 3113510400 310 13 201 1 :=
  finish (rs:=row201_1) (by decide) (by decide) (consOK (r:=⟨b13,p199⟩) atlas13 o199 (consOK (r:=⟨b14,p200⟩) atlas14 o200 (consOK (r:=⟨b15,p201⟩) atlas15 o201 (consOK (r:=⟨b16,p202⟩) atlas16 o202 (consOK (r:=⟨b17,p203⟩) atlas17 o203 nilOK))))) (by decide +kernel)
def row202_0 : List Row := [⟨b03,p200⟩,⟨b04,p201⟩,⟨b05,p202⟩,⟨b06,p203⟩,⟨b07,p204⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check202_0 : Done 3113510400 310 13 202 0 :=
  finish (rs:=row202_0) (by decide) (by decide) (consOK (r:=⟨b03,p200⟩) atlas03 o200 (consOK (r:=⟨b04,p201⟩) atlas04 o201 (consOK (r:=⟨b05,p202⟩) atlas05 o202 (consOK (r:=⟨b06,p203⟩) atlas06 o203 (consOK (r:=⟨b07,p204⟩) atlas07 o204 nilOK))))) (by decide +kernel)
def row202_1 : List Row := [⟨b13,p200⟩,⟨b14,p201⟩,⟨b15,p202⟩,⟨b16,p203⟩,⟨b17,p204⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check202_1 : Done 3113510400 310 13 202 1 :=
  finish (rs:=row202_1) (by decide) (by decide) (consOK (r:=⟨b13,p200⟩) atlas13 o200 (consOK (r:=⟨b14,p201⟩) atlas14 o201 (consOK (r:=⟨b15,p202⟩) atlas15 o202 (consOK (r:=⟨b16,p203⟩) atlas16 o203 (consOK (r:=⟨b17,p204⟩) atlas17 o204 nilOK))))) (by decide +kernel)
def row203_0 : List Row := [⟨b03,p201⟩,⟨b04,p202⟩,⟨b05,p203⟩,⟨b06,p204⟩,⟨b07,p205⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check203_0 : Done 3113510400 310 13 203 0 :=
  finish (rs:=row203_0) (by decide) (by decide) (consOK (r:=⟨b03,p201⟩) atlas03 o201 (consOK (r:=⟨b04,p202⟩) atlas04 o202 (consOK (r:=⟨b05,p203⟩) atlas05 o203 (consOK (r:=⟨b06,p204⟩) atlas06 o204 (consOK (r:=⟨b07,p205⟩) atlas07 o205 nilOK))))) (by decide +kernel)
def row203_1 : List Row := [⟨b13,p201⟩,⟨b14,p202⟩,⟨b15,p203⟩,⟨b16,p204⟩,⟨b17,p205⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check203_1 : Done 3113510400 310 13 203 1 :=
  finish (rs:=row203_1) (by decide) (by decide) (consOK (r:=⟨b13,p201⟩) atlas13 o201 (consOK (r:=⟨b14,p202⟩) atlas14 o202 (consOK (r:=⟨b15,p203⟩) atlas15 o203 (consOK (r:=⟨b16,p204⟩) atlas16 o204 (consOK (r:=⟨b17,p205⟩) atlas17 o205 nilOK))))) (by decide +kernel)
def row204_0 : List Row := [⟨b03,p202⟩,⟨b04,p203⟩,⟨b05,p204⟩,⟨b06,p205⟩,⟨b07,p206⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check204_0 : Done 3113510400 310 13 204 0 :=
  finish (rs:=row204_0) (by decide) (by decide) (consOK (r:=⟨b03,p202⟩) atlas03 o202 (consOK (r:=⟨b04,p203⟩) atlas04 o203 (consOK (r:=⟨b05,p204⟩) atlas05 o204 (consOK (r:=⟨b06,p205⟩) atlas06 o205 (consOK (r:=⟨b07,p206⟩) atlas07 o206 nilOK))))) (by decide +kernel)
def row204_1 : List Row := [⟨b13,p202⟩,⟨b14,p203⟩,⟨b15,p204⟩,⟨b16,p205⟩,⟨b17,p206⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check204_1 : Done 3113510400 310 13 204 1 :=
  finish (rs:=row204_1) (by decide) (by decide) (consOK (r:=⟨b13,p202⟩) atlas13 o202 (consOK (r:=⟨b14,p203⟩) atlas14 o203 (consOK (r:=⟨b15,p204⟩) atlas15 o204 (consOK (r:=⟨b16,p205⟩) atlas16 o205 (consOK (r:=⟨b17,p206⟩) atlas17 o206 nilOK))))) (by decide +kernel)
def row205_0 : List Row := [⟨b03,p203⟩,⟨b04,p204⟩,⟨b05,p205⟩,⟨b06,p206⟩,⟨b07,p207⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check205_0 : Done 3113510400 310 13 205 0 :=
  finish (rs:=row205_0) (by decide) (by decide) (consOK (r:=⟨b03,p203⟩) atlas03 o203 (consOK (r:=⟨b04,p204⟩) atlas04 o204 (consOK (r:=⟨b05,p205⟩) atlas05 o205 (consOK (r:=⟨b06,p206⟩) atlas06 o206 (consOK (r:=⟨b07,p207⟩) atlas07 o207 nilOK))))) (by decide +kernel)
def row205_1 : List Row := [⟨b13,p203⟩,⟨b14,p204⟩,⟨b15,p205⟩,⟨b16,p206⟩,⟨b17,p207⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check205_1 : Done 3113510400 310 13 205 1 :=
  finish (rs:=row205_1) (by decide) (by decide) (consOK (r:=⟨b13,p203⟩) atlas13 o203 (consOK (r:=⟨b14,p204⟩) atlas14 o204 (consOK (r:=⟨b15,p205⟩) atlas15 o205 (consOK (r:=⟨b16,p206⟩) atlas16 o206 (consOK (r:=⟨b17,p207⟩) atlas17 o207 nilOK))))) (by decide +kernel)
def row206_0 : List Row := [⟨b03,p204⟩,⟨b04,p205⟩,⟨b05,p206⟩,⟨b06,p207⟩,⟨b07,p208⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check206_0 : Done 3113510400 310 13 206 0 :=
  finish (rs:=row206_0) (by decide) (by decide) (consOK (r:=⟨b03,p204⟩) atlas03 o204 (consOK (r:=⟨b04,p205⟩) atlas04 o205 (consOK (r:=⟨b05,p206⟩) atlas05 o206 (consOK (r:=⟨b06,p207⟩) atlas06 o207 (consOK (r:=⟨b07,p208⟩) atlas07 o208 nilOK))))) (by decide +kernel)
def row206_1 : List Row := [⟨b13,p204⟩,⟨b14,p205⟩,⟨b15,p206⟩,⟨b16,p207⟩,⟨b17,p208⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check206_1 : Done 3113510400 310 13 206 1 :=
  finish (rs:=row206_1) (by decide) (by decide) (consOK (r:=⟨b13,p204⟩) atlas13 o204 (consOK (r:=⟨b14,p205⟩) atlas14 o205 (consOK (r:=⟨b15,p206⟩) atlas15 o206 (consOK (r:=⟨b16,p207⟩) atlas16 o207 (consOK (r:=⟨b17,p208⟩) atlas17 o208 nilOK))))) (by decide +kernel)
def row207_0 : List Row := [⟨b03,p205⟩,⟨b04,p206⟩,⟨b05,p207⟩,⟨b06,p208⟩,⟨b07,p209⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check207_0 : Done 3113510400 310 13 207 0 :=
  finish (rs:=row207_0) (by decide) (by decide) (consOK (r:=⟨b03,p205⟩) atlas03 o205 (consOK (r:=⟨b04,p206⟩) atlas04 o206 (consOK (r:=⟨b05,p207⟩) atlas05 o207 (consOK (r:=⟨b06,p208⟩) atlas06 o208 (consOK (r:=⟨b07,p209⟩) atlas07 o209 nilOK))))) (by decide +kernel)
def row207_1 : List Row := [⟨b13,p205⟩,⟨b14,p206⟩,⟨b15,p207⟩,⟨b16,p208⟩,⟨b17,p209⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check207_1 : Done 3113510400 310 13 207 1 :=
  finish (rs:=row207_1) (by decide) (by decide) (consOK (r:=⟨b13,p205⟩) atlas13 o205 (consOK (r:=⟨b14,p206⟩) atlas14 o206 (consOK (r:=⟨b15,p207⟩) atlas15 o207 (consOK (r:=⟨b16,p208⟩) atlas16 o208 (consOK (r:=⟨b17,p209⟩) atlas17 o209 nilOK))))) (by decide +kernel)
def row208_0 : List Row := [⟨b03,p206⟩,⟨b04,p207⟩,⟨b05,p208⟩,⟨b06,p209⟩,⟨b07,p210⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check208_0 : Done 3113510400 310 13 208 0 :=
  finish (rs:=row208_0) (by decide) (by decide) (consOK (r:=⟨b03,p206⟩) atlas03 o206 (consOK (r:=⟨b04,p207⟩) atlas04 o207 (consOK (r:=⟨b05,p208⟩) atlas05 o208 (consOK (r:=⟨b06,p209⟩) atlas06 o209 (consOK (r:=⟨b07,p210⟩) atlas07 o210 nilOK))))) (by decide +kernel)
def row208_1 : List Row := [⟨b13,p206⟩,⟨b14,p207⟩,⟨b15,p208⟩,⟨b16,p209⟩,⟨b17,p210⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check208_1 : Done 3113510400 310 13 208 1 :=
  finish (rs:=row208_1) (by decide) (by decide) (consOK (r:=⟨b13,p206⟩) atlas13 o206 (consOK (r:=⟨b14,p207⟩) atlas14 o207 (consOK (r:=⟨b15,p208⟩) atlas15 o208 (consOK (r:=⟨b16,p209⟩) atlas16 o209 (consOK (r:=⟨b17,p210⟩) atlas17 o210 nilOK))))) (by decide +kernel)
def row209_0 : List Row := [⟨b03,p207⟩,⟨b04,p208⟩,⟨b05,p209⟩,⟨b06,p210⟩,⟨b07,p211⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check209_0 : Done 3113510400 310 13 209 0 :=
  finish (rs:=row209_0) (by decide) (by decide) (consOK (r:=⟨b03,p207⟩) atlas03 o207 (consOK (r:=⟨b04,p208⟩) atlas04 o208 (consOK (r:=⟨b05,p209⟩) atlas05 o209 (consOK (r:=⟨b06,p210⟩) atlas06 o210 (consOK (r:=⟨b07,p211⟩) atlas07 o211 nilOK))))) (by decide +kernel)
def row209_1 : List Row := [⟨b13,p207⟩,⟨b14,p208⟩,⟨b15,p209⟩,⟨b16,p210⟩,⟨b17,p211⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check209_1 : Done 3113510400 310 13 209 1 :=
  finish (rs:=row209_1) (by decide) (by decide) (consOK (r:=⟨b13,p207⟩) atlas13 o207 (consOK (r:=⟨b14,p208⟩) atlas14 o208 (consOK (r:=⟨b15,p209⟩) atlas15 o209 (consOK (r:=⟨b16,p210⟩) atlas16 o210 (consOK (r:=⟨b17,p211⟩) atlas17 o211 nilOK))))) (by decide +kernel)
def row210_0 : List Row := [⟨b03,p208⟩,⟨b04,p209⟩,⟨b05,p210⟩,⟨b06,p211⟩,⟨b07,p212⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check210_0 : Done 3113510400 310 13 210 0 :=
  finish (rs:=row210_0) (by decide) (by decide) (consOK (r:=⟨b03,p208⟩) atlas03 o208 (consOK (r:=⟨b04,p209⟩) atlas04 o209 (consOK (r:=⟨b05,p210⟩) atlas05 o210 (consOK (r:=⟨b06,p211⟩) atlas06 o211 (consOK (r:=⟨b07,p212⟩) atlas07 o212 nilOK))))) (by decide +kernel)
def row210_1 : List Row := [⟨b13,p208⟩,⟨b14,p209⟩,⟨b15,p210⟩,⟨b16,p211⟩,⟨b17,p212⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check210_1 : Done 3113510400 310 13 210 1 :=
  finish (rs:=row210_1) (by decide) (by decide) (consOK (r:=⟨b13,p208⟩) atlas13 o208 (consOK (r:=⟨b14,p209⟩) atlas14 o209 (consOK (r:=⟨b15,p210⟩) atlas15 o210 (consOK (r:=⟨b16,p211⟩) atlas16 o211 (consOK (r:=⟨b17,p212⟩) atlas17 o212 nilOK))))) (by decide +kernel)
def row211_0 : List Row := [⟨b03,p209⟩,⟨b04,p210⟩,⟨b05,p211⟩,⟨b06,p212⟩,⟨b07,p213⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check211_0 : Done 3113510400 310 13 211 0 :=
  finish (rs:=row211_0) (by decide) (by decide) (consOK (r:=⟨b03,p209⟩) atlas03 o209 (consOK (r:=⟨b04,p210⟩) atlas04 o210 (consOK (r:=⟨b05,p211⟩) atlas05 o211 (consOK (r:=⟨b06,p212⟩) atlas06 o212 (consOK (r:=⟨b07,p213⟩) atlas07 o213 nilOK))))) (by decide +kernel)
def row211_1 : List Row := [⟨b13,p209⟩,⟨b14,p210⟩,⟨b15,p211⟩,⟨b16,p212⟩,⟨b17,p213⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check211_1 : Done 3113510400 310 13 211 1 :=
  finish (rs:=row211_1) (by decide) (by decide) (consOK (r:=⟨b13,p209⟩) atlas13 o209 (consOK (r:=⟨b14,p210⟩) atlas14 o210 (consOK (r:=⟨b15,p211⟩) atlas15 o211 (consOK (r:=⟨b16,p212⟩) atlas16 o212 (consOK (r:=⟨b17,p213⟩) atlas17 o213 nilOK))))) (by decide +kernel)
def row212_0 : List Row := [⟨b03,p210⟩,⟨b04,p211⟩,⟨b05,p212⟩,⟨b06,p213⟩,⟨b07,p214⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check212_0 : Done 3113510400 310 13 212 0 :=
  finish (rs:=row212_0) (by decide) (by decide) (consOK (r:=⟨b03,p210⟩) atlas03 o210 (consOK (r:=⟨b04,p211⟩) atlas04 o211 (consOK (r:=⟨b05,p212⟩) atlas05 o212 (consOK (r:=⟨b06,p213⟩) atlas06 o213 (consOK (r:=⟨b07,p214⟩) atlas07 o214 nilOK))))) (by decide +kernel)
def row212_1 : List Row := [⟨b13,p210⟩,⟨b14,p211⟩,⟨b15,p212⟩,⟨b16,p213⟩,⟨b17,p214⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check212_1 : Done 3113510400 310 13 212 1 :=
  finish (rs:=row212_1) (by decide) (by decide) (consOK (r:=⟨b13,p210⟩) atlas13 o210 (consOK (r:=⟨b14,p211⟩) atlas14 o211 (consOK (r:=⟨b15,p212⟩) atlas15 o212 (consOK (r:=⟨b16,p213⟩) atlas16 o213 (consOK (r:=⟨b17,p214⟩) atlas17 o214 nilOK))))) (by decide +kernel)
def row213_0 : List Row := [⟨b03,p211⟩,⟨b04,p212⟩,⟨b05,p213⟩,⟨b06,p214⟩,⟨b07,p215⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check213_0 : Done 3113510400 310 13 213 0 :=
  finish (rs:=row213_0) (by decide) (by decide) (consOK (r:=⟨b03,p211⟩) atlas03 o211 (consOK (r:=⟨b04,p212⟩) atlas04 o212 (consOK (r:=⟨b05,p213⟩) atlas05 o213 (consOK (r:=⟨b06,p214⟩) atlas06 o214 (consOK (r:=⟨b07,p215⟩) atlas07 o215 nilOK))))) (by decide +kernel)
def row213_1 : List Row := [⟨b13,p211⟩,⟨b14,p212⟩,⟨b15,p213⟩,⟨b16,p214⟩,⟨b17,p215⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check213_1 : Done 3113510400 310 13 213 1 :=
  finish (rs:=row213_1) (by decide) (by decide) (consOK (r:=⟨b13,p211⟩) atlas13 o211 (consOK (r:=⟨b14,p212⟩) atlas14 o212 (consOK (r:=⟨b15,p213⟩) atlas15 o213 (consOK (r:=⟨b16,p214⟩) atlas16 o214 (consOK (r:=⟨b17,p215⟩) atlas17 o215 nilOK))))) (by decide +kernel)
def row214_0 : List Row := [⟨b03,p212⟩,⟨b04,p213⟩,⟨b05,p214⟩,⟨b06,p215⟩,⟨b07,p216⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check214_0 : Done 3113510400 310 13 214 0 :=
  finish (rs:=row214_0) (by decide) (by decide) (consOK (r:=⟨b03,p212⟩) atlas03 o212 (consOK (r:=⟨b04,p213⟩) atlas04 o213 (consOK (r:=⟨b05,p214⟩) atlas05 o214 (consOK (r:=⟨b06,p215⟩) atlas06 o215 (consOK (r:=⟨b07,p216⟩) atlas07 o216 nilOK))))) (by decide +kernel)
def row214_1 : List Row := [⟨b13,p212⟩,⟨b14,p213⟩,⟨b15,p214⟩,⟨b16,p215⟩,⟨b17,p216⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check214_1 : Done 3113510400 310 13 214 1 :=
  finish (rs:=row214_1) (by decide) (by decide) (consOK (r:=⟨b13,p212⟩) atlas13 o212 (consOK (r:=⟨b14,p213⟩) atlas14 o213 (consOK (r:=⟨b15,p214⟩) atlas15 o214 (consOK (r:=⟨b16,p215⟩) atlas16 o215 (consOK (r:=⟨b17,p216⟩) atlas17 o216 nilOK))))) (by decide +kernel)
def row215_0 : List Row := [⟨b03,p213⟩,⟨b04,p214⟩,⟨b05,p215⟩,⟨b06,p216⟩,⟨b07,p217⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check215_0 : Done 3113510400 310 13 215 0 :=
  finish (rs:=row215_0) (by decide) (by decide) (consOK (r:=⟨b03,p213⟩) atlas03 o213 (consOK (r:=⟨b04,p214⟩) atlas04 o214 (consOK (r:=⟨b05,p215⟩) atlas05 o215 (consOK (r:=⟨b06,p216⟩) atlas06 o216 (consOK (r:=⟨b07,p217⟩) atlas07 o217 nilOK))))) (by decide +kernel)
def row215_1 : List Row := [⟨b13,p213⟩,⟨b14,p214⟩,⟨b15,p215⟩,⟨b16,p216⟩,⟨b17,p217⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check215_1 : Done 3113510400 310 13 215 1 :=
  finish (rs:=row215_1) (by decide) (by decide) (consOK (r:=⟨b13,p213⟩) atlas13 o213 (consOK (r:=⟨b14,p214⟩) atlas14 o214 (consOK (r:=⟨b15,p215⟩) atlas15 o215 (consOK (r:=⟨b16,p216⟩) atlas16 o216 (consOK (r:=⟨b17,p217⟩) atlas17 o217 nilOK))))) (by decide +kernel)
def row216_0 : List Row := [⟨b03,p214⟩,⟨b04,p215⟩,⟨b05,p216⟩,⟨b06,p217⟩,⟨b07,p218⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check216_0 : Done 3113510400 310 13 216 0 :=
  finish (rs:=row216_0) (by decide) (by decide) (consOK (r:=⟨b03,p214⟩) atlas03 o214 (consOK (r:=⟨b04,p215⟩) atlas04 o215 (consOK (r:=⟨b05,p216⟩) atlas05 o216 (consOK (r:=⟨b06,p217⟩) atlas06 o217 (consOK (r:=⟨b07,p218⟩) atlas07 o218 nilOK))))) (by decide +kernel)
def row216_1 : List Row := [⟨b13,p214⟩,⟨b14,p215⟩,⟨b15,p216⟩,⟨b16,p217⟩,⟨b17,p218⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check216_1 : Done 3113510400 310 13 216 1 :=
  finish (rs:=row216_1) (by decide) (by decide) (consOK (r:=⟨b13,p214⟩) atlas13 o214 (consOK (r:=⟨b14,p215⟩) atlas14 o215 (consOK (r:=⟨b15,p216⟩) atlas15 o216 (consOK (r:=⟨b16,p217⟩) atlas16 o217 (consOK (r:=⟨b17,p218⟩) atlas17 o218 nilOK))))) (by decide +kernel)
def row217_0 : List Row := [⟨b03,p215⟩,⟨b04,p216⟩,⟨b05,p217⟩,⟨b06,p218⟩,⟨b07,p219⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check217_0 : Done 3113510400 310 13 217 0 :=
  finish (rs:=row217_0) (by decide) (by decide) (consOK (r:=⟨b03,p215⟩) atlas03 o215 (consOK (r:=⟨b04,p216⟩) atlas04 o216 (consOK (r:=⟨b05,p217⟩) atlas05 o217 (consOK (r:=⟨b06,p218⟩) atlas06 o218 (consOK (r:=⟨b07,p219⟩) atlas07 o219 nilOK))))) (by decide +kernel)
def row217_1 : List Row := [⟨b13,p215⟩,⟨b14,p216⟩,⟨b15,p217⟩,⟨b16,p218⟩,⟨b17,p219⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check217_1 : Done 3113510400 310 13 217 1 :=
  finish (rs:=row217_1) (by decide) (by decide) (consOK (r:=⟨b13,p215⟩) atlas13 o215 (consOK (r:=⟨b14,p216⟩) atlas14 o216 (consOK (r:=⟨b15,p217⟩) atlas15 o217 (consOK (r:=⟨b16,p218⟩) atlas16 o218 (consOK (r:=⟨b17,p219⟩) atlas17 o219 nilOK))))) (by decide +kernel)
def row218_0 : List Row := [⟨b03,p216⟩,⟨b04,p217⟩,⟨b05,p218⟩,⟨b06,p219⟩,⟨b07,p220⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check218_0 : Done 3113510400 310 13 218 0 :=
  finish (rs:=row218_0) (by decide) (by decide) (consOK (r:=⟨b03,p216⟩) atlas03 o216 (consOK (r:=⟨b04,p217⟩) atlas04 o217 (consOK (r:=⟨b05,p218⟩) atlas05 o218 (consOK (r:=⟨b06,p219⟩) atlas06 o219 (consOK (r:=⟨b07,p220⟩) atlas07 o220 nilOK))))) (by decide +kernel)
def row218_1 : List Row := [⟨b13,p216⟩,⟨b14,p217⟩,⟨b15,p218⟩,⟨b16,p219⟩,⟨b17,p220⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check218_1 : Done 3113510400 310 13 218 1 :=
  finish (rs:=row218_1) (by decide) (by decide) (consOK (r:=⟨b13,p216⟩) atlas13 o216 (consOK (r:=⟨b14,p217⟩) atlas14 o217 (consOK (r:=⟨b15,p218⟩) atlas15 o218 (consOK (r:=⟨b16,p219⟩) atlas16 o219 (consOK (r:=⟨b17,p220⟩) atlas17 o220 nilOK))))) (by decide +kernel)
def row219_0 : List Row := [⟨b03,p217⟩,⟨b04,p218⟩,⟨b05,p219⟩,⟨b06,p220⟩,⟨b07,p221⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check219_0 : Done 3113510400 310 13 219 0 :=
  finish (rs:=row219_0) (by decide) (by decide) (consOK (r:=⟨b03,p217⟩) atlas03 o217 (consOK (r:=⟨b04,p218⟩) atlas04 o218 (consOK (r:=⟨b05,p219⟩) atlas05 o219 (consOK (r:=⟨b06,p220⟩) atlas06 o220 (consOK (r:=⟨b07,p221⟩) atlas07 o221 nilOK))))) (by decide +kernel)
def row219_1 : List Row := [⟨b13,p217⟩,⟨b14,p218⟩,⟨b15,p219⟩,⟨b16,p220⟩,⟨b17,p221⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check219_1 : Done 3113510400 310 13 219 1 :=
  finish (rs:=row219_1) (by decide) (by decide) (consOK (r:=⟨b13,p217⟩) atlas13 o217 (consOK (r:=⟨b14,p218⟩) atlas14 o218 (consOK (r:=⟨b15,p219⟩) atlas15 o219 (consOK (r:=⟨b16,p220⟩) atlas16 o220 (consOK (r:=⟨b17,p221⟩) atlas17 o221 nilOK))))) (by decide +kernel)
def row220_0 : List Row := [⟨b03,p218⟩,⟨b04,p219⟩,⟨b05,p220⟩,⟨b06,p221⟩,⟨b07,p222⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check220_0 : Done 3113510400 310 13 220 0 :=
  finish (rs:=row220_0) (by decide) (by decide) (consOK (r:=⟨b03,p218⟩) atlas03 o218 (consOK (r:=⟨b04,p219⟩) atlas04 o219 (consOK (r:=⟨b05,p220⟩) atlas05 o220 (consOK (r:=⟨b06,p221⟩) atlas06 o221 (consOK (r:=⟨b07,p222⟩) atlas07 o222 nilOK))))) (by decide +kernel)
def row220_1 : List Row := [⟨b13,p218⟩,⟨b14,p219⟩,⟨b15,p220⟩,⟨b16,p221⟩,⟨b17,p222⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check220_1 : Done 3113510400 310 13 220 1 :=
  finish (rs:=row220_1) (by decide) (by decide) (consOK (r:=⟨b13,p218⟩) atlas13 o218 (consOK (r:=⟨b14,p219⟩) atlas14 o219 (consOK (r:=⟨b15,p220⟩) atlas15 o220 (consOK (r:=⟨b16,p221⟩) atlas16 o221 (consOK (r:=⟨b17,p222⟩) atlas17 o222 nilOK))))) (by decide +kernel)
def row221_0 : List Row := [⟨b03,p219⟩,⟨b04,p220⟩,⟨b05,p221⟩,⟨b06,p222⟩,⟨b07,p223⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check221_0 : Done 3113510400 310 13 221 0 :=
  finish (rs:=row221_0) (by decide) (by decide) (consOK (r:=⟨b03,p219⟩) atlas03 o219 (consOK (r:=⟨b04,p220⟩) atlas04 o220 (consOK (r:=⟨b05,p221⟩) atlas05 o221 (consOK (r:=⟨b06,p222⟩) atlas06 o222 (consOK (r:=⟨b07,p223⟩) atlas07 o223 nilOK))))) (by decide +kernel)
def row221_1 : List Row := [⟨b13,p219⟩,⟨b14,p220⟩,⟨b15,p221⟩,⟨b16,p222⟩,⟨b17,p223⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check221_1 : Done 3113510400 310 13 221 1 :=
  finish (rs:=row221_1) (by decide) (by decide) (consOK (r:=⟨b13,p219⟩) atlas13 o219 (consOK (r:=⟨b14,p220⟩) atlas14 o220 (consOK (r:=⟨b15,p221⟩) atlas15 o221 (consOK (r:=⟨b16,p222⟩) atlas16 o222 (consOK (r:=⟨b17,p223⟩) atlas17 o223 nilOK))))) (by decide +kernel)
def row222_0 : List Row := [⟨b03,p220⟩,⟨b04,p221⟩,⟨b05,p222⟩,⟨b06,p223⟩,⟨b07,p224⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check222_0 : Done 3113510400 310 13 222 0 :=
  finish (rs:=row222_0) (by decide) (by decide) (consOK (r:=⟨b03,p220⟩) atlas03 o220 (consOK (r:=⟨b04,p221⟩) atlas04 o221 (consOK (r:=⟨b05,p222⟩) atlas05 o222 (consOK (r:=⟨b06,p223⟩) atlas06 o223 (consOK (r:=⟨b07,p224⟩) atlas07 o224 nilOK))))) (by decide +kernel)
def row222_1 : List Row := [⟨b13,p220⟩,⟨b14,p221⟩,⟨b15,p222⟩,⟨b16,p223⟩,⟨b17,p224⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check222_1 : Done 3113510400 310 13 222 1 :=
  finish (rs:=row222_1) (by decide) (by decide) (consOK (r:=⟨b13,p220⟩) atlas13 o220 (consOK (r:=⟨b14,p221⟩) atlas14 o221 (consOK (r:=⟨b15,p222⟩) atlas15 o222 (consOK (r:=⟨b16,p223⟩) atlas16 o223 (consOK (r:=⟨b17,p224⟩) atlas17 o224 nilOK))))) (by decide +kernel)
def row223_0 : List Row := [⟨b03,p221⟩,⟨b04,p222⟩,⟨b05,p223⟩,⟨b06,p224⟩,⟨b07,p225⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check223_0 : Done 3113510400 310 13 223 0 :=
  finish (rs:=row223_0) (by decide) (by decide) (consOK (r:=⟨b03,p221⟩) atlas03 o221 (consOK (r:=⟨b04,p222⟩) atlas04 o222 (consOK (r:=⟨b05,p223⟩) atlas05 o223 (consOK (r:=⟨b06,p224⟩) atlas06 o224 (consOK (r:=⟨b07,p225⟩) atlas07 o225 nilOK))))) (by decide +kernel)
def row223_1 : List Row := [⟨b13,p221⟩,⟨b14,p222⟩,⟨b15,p223⟩,⟨b16,p224⟩,⟨b17,p225⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check223_1 : Done 3113510400 310 13 223 1 :=
  finish (rs:=row223_1) (by decide) (by decide) (consOK (r:=⟨b13,p221⟩) atlas13 o221 (consOK (r:=⟨b14,p222⟩) atlas14 o222 (consOK (r:=⟨b15,p223⟩) atlas15 o223 (consOK (r:=⟨b16,p224⟩) atlas16 o224 (consOK (r:=⟨b17,p225⟩) atlas17 o225 nilOK))))) (by decide +kernel)
def row224_0 : List Row := [⟨b03,p222⟩,⟨b04,p223⟩,⟨b05,p224⟩,⟨b06,p225⟩,⟨b07,p226⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check224_0 : Done 3113510400 310 13 224 0 :=
  finish (rs:=row224_0) (by decide) (by decide) (consOK (r:=⟨b03,p222⟩) atlas03 o222 (consOK (r:=⟨b04,p223⟩) atlas04 o223 (consOK (r:=⟨b05,p224⟩) atlas05 o224 (consOK (r:=⟨b06,p225⟩) atlas06 o225 (consOK (r:=⟨b07,p226⟩) atlas07 o226 nilOK))))) (by decide +kernel)
def row224_1 : List Row := [⟨b13,p222⟩,⟨b14,p223⟩,⟨b15,p224⟩,⟨b16,p225⟩,⟨b17,p226⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check224_1 : Done 3113510400 310 13 224 1 :=
  finish (rs:=row224_1) (by decide) (by decide) (consOK (r:=⟨b13,p222⟩) atlas13 o222 (consOK (r:=⟨b14,p223⟩) atlas14 o223 (consOK (r:=⟨b15,p224⟩) atlas15 o224 (consOK (r:=⟨b16,p225⟩) atlas16 o225 (consOK (r:=⟨b17,p226⟩) atlas17 o226 nilOK))))) (by decide +kernel)
def row225_0 : List Row := [⟨b03,p223⟩,⟨b04,p224⟩,⟨b05,p225⟩,⟨b06,p226⟩,⟨b07,p227⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check225_0 : Done 3113510400 310 13 225 0 :=
  finish (rs:=row225_0) (by decide) (by decide) (consOK (r:=⟨b03,p223⟩) atlas03 o223 (consOK (r:=⟨b04,p224⟩) atlas04 o224 (consOK (r:=⟨b05,p225⟩) atlas05 o225 (consOK (r:=⟨b06,p226⟩) atlas06 o226 (consOK (r:=⟨b07,p227⟩) atlas07 o227 nilOK))))) (by decide +kernel)
def row225_1 : List Row := [⟨b13,p223⟩,⟨b14,p224⟩,⟨b15,p225⟩,⟨b16,p226⟩,⟨b17,p227⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check225_1 : Done 3113510400 310 13 225 1 :=
  finish (rs:=row225_1) (by decide) (by decide) (consOK (r:=⟨b13,p223⟩) atlas13 o223 (consOK (r:=⟨b14,p224⟩) atlas14 o224 (consOK (r:=⟨b15,p225⟩) atlas15 o225 (consOK (r:=⟨b16,p226⟩) atlas16 o226 (consOK (r:=⟨b17,p227⟩) atlas17 o227 nilOK))))) (by decide +kernel)
def row226_0 : List Row := [⟨b03,p224⟩,⟨b04,p225⟩,⟨b05,p226⟩,⟨b06,p227⟩,⟨b07,p228⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check226_0 : Done 3113510400 310 13 226 0 :=
  finish (rs:=row226_0) (by decide) (by decide) (consOK (r:=⟨b03,p224⟩) atlas03 o224 (consOK (r:=⟨b04,p225⟩) atlas04 o225 (consOK (r:=⟨b05,p226⟩) atlas05 o226 (consOK (r:=⟨b06,p227⟩) atlas06 o227 (consOK (r:=⟨b07,p228⟩) atlas07 o228 nilOK))))) (by decide +kernel)
def row226_1 : List Row := [⟨b13,p224⟩,⟨b14,p225⟩,⟨b15,p226⟩,⟨b16,p227⟩,⟨b17,p228⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check226_1 : Done 3113510400 310 13 226 1 :=
  finish (rs:=row226_1) (by decide) (by decide) (consOK (r:=⟨b13,p224⟩) atlas13 o224 (consOK (r:=⟨b14,p225⟩) atlas14 o225 (consOK (r:=⟨b15,p226⟩) atlas15 o226 (consOK (r:=⟨b16,p227⟩) atlas16 o227 (consOK (r:=⟨b17,p228⟩) atlas17 o228 nilOK))))) (by decide +kernel)
def row227_0 : List Row := [⟨b03,p225⟩,⟨b04,p226⟩,⟨b05,p227⟩,⟨b06,p228⟩,⟨b07,p229⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check227_0 : Done 3113510400 310 13 227 0 :=
  finish (rs:=row227_0) (by decide) (by decide) (consOK (r:=⟨b03,p225⟩) atlas03 o225 (consOK (r:=⟨b04,p226⟩) atlas04 o226 (consOK (r:=⟨b05,p227⟩) atlas05 o227 (consOK (r:=⟨b06,p228⟩) atlas06 o228 (consOK (r:=⟨b07,p229⟩) atlas07 o229 nilOK))))) (by decide +kernel)
def row227_1 : List Row := [⟨b13,p225⟩,⟨b14,p226⟩,⟨b15,p227⟩,⟨b16,p228⟩,⟨b17,p229⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check227_1 : Done 3113510400 310 13 227 1 :=
  finish (rs:=row227_1) (by decide) (by decide) (consOK (r:=⟨b13,p225⟩) atlas13 o225 (consOK (r:=⟨b14,p226⟩) atlas14 o226 (consOK (r:=⟨b15,p227⟩) atlas15 o227 (consOK (r:=⟨b16,p228⟩) atlas16 o228 (consOK (r:=⟨b17,p229⟩) atlas17 o229 nilOK))))) (by decide +kernel)
def row228_0 : List Row := [⟨b03,p226⟩,⟨b04,p227⟩,⟨b05,p228⟩,⟨b06,p229⟩,⟨b07,p230⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check228_0 : Done 3113510400 310 13 228 0 :=
  finish (rs:=row228_0) (by decide) (by decide) (consOK (r:=⟨b03,p226⟩) atlas03 o226 (consOK (r:=⟨b04,p227⟩) atlas04 o227 (consOK (r:=⟨b05,p228⟩) atlas05 o228 (consOK (r:=⟨b06,p229⟩) atlas06 o229 (consOK (r:=⟨b07,p230⟩) atlas07 o230 nilOK))))) (by decide +kernel)
def row228_1 : List Row := [⟨b13,p226⟩,⟨b14,p227⟩,⟨b15,p228⟩,⟨b16,p229⟩,⟨b17,p230⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check228_1 : Done 3113510400 310 13 228 1 :=
  finish (rs:=row228_1) (by decide) (by decide) (consOK (r:=⟨b13,p226⟩) atlas13 o226 (consOK (r:=⟨b14,p227⟩) atlas14 o227 (consOK (r:=⟨b15,p228⟩) atlas15 o228 (consOK (r:=⟨b16,p229⟩) atlas16 o229 (consOK (r:=⟨b17,p230⟩) atlas17 o230 nilOK))))) (by decide +kernel)
def row229_0 : List Row := [⟨b03,p227⟩,⟨b04,p228⟩,⟨b05,p229⟩,⟨b06,p230⟩,⟨b07,p231⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check229_0 : Done 3113510400 310 13 229 0 :=
  finish (rs:=row229_0) (by decide) (by decide) (consOK (r:=⟨b03,p227⟩) atlas03 o227 (consOK (r:=⟨b04,p228⟩) atlas04 o228 (consOK (r:=⟨b05,p229⟩) atlas05 o229 (consOK (r:=⟨b06,p230⟩) atlas06 o230 (consOK (r:=⟨b07,p231⟩) atlas07 o231 nilOK))))) (by decide +kernel)
def row229_1 : List Row := [⟨b13,p227⟩,⟨b14,p228⟩,⟨b15,p229⟩,⟨b16,p230⟩,⟨b17,p231⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check229_1 : Done 3113510400 310 13 229 1 :=
  finish (rs:=row229_1) (by decide) (by decide) (consOK (r:=⟨b13,p227⟩) atlas13 o227 (consOK (r:=⟨b14,p228⟩) atlas14 o228 (consOK (r:=⟨b15,p229⟩) atlas15 o229 (consOK (r:=⟨b16,p230⟩) atlas16 o230 (consOK (r:=⟨b17,p231⟩) atlas17 o231 nilOK))))) (by decide +kernel)
def row230_0 : List Row := [⟨b03,p228⟩,⟨b04,p229⟩,⟨b05,p230⟩,⟨b06,p231⟩,⟨b07,p232⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check230_0 : Done 3113510400 310 13 230 0 :=
  finish (rs:=row230_0) (by decide) (by decide) (consOK (r:=⟨b03,p228⟩) atlas03 o228 (consOK (r:=⟨b04,p229⟩) atlas04 o229 (consOK (r:=⟨b05,p230⟩) atlas05 o230 (consOK (r:=⟨b06,p231⟩) atlas06 o231 (consOK (r:=⟨b07,p232⟩) atlas07 o232 nilOK))))) (by decide +kernel)
def row230_1 : List Row := [⟨b13,p228⟩,⟨b14,p229⟩,⟨b15,p230⟩,⟨b16,p231⟩,⟨b17,p232⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check230_1 : Done 3113510400 310 13 230 1 :=
  finish (rs:=row230_1) (by decide) (by decide) (consOK (r:=⟨b13,p228⟩) atlas13 o228 (consOK (r:=⟨b14,p229⟩) atlas14 o229 (consOK (r:=⟨b15,p230⟩) atlas15 o230 (consOK (r:=⟨b16,p231⟩) atlas16 o231 (consOK (r:=⟨b17,p232⟩) atlas17 o232 nilOK))))) (by decide +kernel)
def row231_0 : List Row := [⟨b03,p229⟩,⟨b04,p230⟩,⟨b05,p231⟩,⟨b06,p232⟩,⟨b07,p233⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check231_0 : Done 3113510400 310 13 231 0 :=
  finish (rs:=row231_0) (by decide) (by decide) (consOK (r:=⟨b03,p229⟩) atlas03 o229 (consOK (r:=⟨b04,p230⟩) atlas04 o230 (consOK (r:=⟨b05,p231⟩) atlas05 o231 (consOK (r:=⟨b06,p232⟩) atlas06 o232 (consOK (r:=⟨b07,p233⟩) atlas07 o233 nilOK))))) (by decide +kernel)
def row231_1 : List Row := [⟨b13,p229⟩,⟨b14,p230⟩,⟨b15,p231⟩,⟨b16,p232⟩,⟨b17,p233⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check231_1 : Done 3113510400 310 13 231 1 :=
  finish (rs:=row231_1) (by decide) (by decide) (consOK (r:=⟨b13,p229⟩) atlas13 o229 (consOK (r:=⟨b14,p230⟩) atlas14 o230 (consOK (r:=⟨b15,p231⟩) atlas15 o231 (consOK (r:=⟨b16,p232⟩) atlas16 o232 (consOK (r:=⟨b17,p233⟩) atlas17 o233 nilOK))))) (by decide +kernel)
def row232_0 : List Row := [⟨b03,p230⟩,⟨b04,p231⟩,⟨b05,p232⟩,⟨b06,p233⟩,⟨b07,p234⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check232_0 : Done 3113510400 310 13 232 0 :=
  finish (rs:=row232_0) (by decide) (by decide) (consOK (r:=⟨b03,p230⟩) atlas03 o230 (consOK (r:=⟨b04,p231⟩) atlas04 o231 (consOK (r:=⟨b05,p232⟩) atlas05 o232 (consOK (r:=⟨b06,p233⟩) atlas06 o233 (consOK (r:=⟨b07,p234⟩) atlas07 o234 nilOK))))) (by decide +kernel)
def row232_1 : List Row := [⟨b13,p230⟩,⟨b14,p231⟩,⟨b15,p232⟩,⟨b16,p233⟩,⟨b17,p234⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check232_1 : Done 3113510400 310 13 232 1 :=
  finish (rs:=row232_1) (by decide) (by decide) (consOK (r:=⟨b13,p230⟩) atlas13 o230 (consOK (r:=⟨b14,p231⟩) atlas14 o231 (consOK (r:=⟨b15,p232⟩) atlas15 o232 (consOK (r:=⟨b16,p233⟩) atlas16 o233 (consOK (r:=⟨b17,p234⟩) atlas17 o234 nilOK))))) (by decide +kernel)
def row233_0 : List Row := [⟨b03,p231⟩,⟨b04,p232⟩,⟨b05,p233⟩,⟨b06,p234⟩,⟨b07,p235⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check233_0 : Done 3113510400 310 13 233 0 :=
  finish (rs:=row233_0) (by decide) (by decide) (consOK (r:=⟨b03,p231⟩) atlas03 o231 (consOK (r:=⟨b04,p232⟩) atlas04 o232 (consOK (r:=⟨b05,p233⟩) atlas05 o233 (consOK (r:=⟨b06,p234⟩) atlas06 o234 (consOK (r:=⟨b07,p235⟩) atlas07 o235 nilOK))))) (by decide +kernel)
def row233_1 : List Row := [⟨b13,p231⟩,⟨b14,p232⟩,⟨b15,p233⟩,⟨b16,p234⟩,⟨b17,p235⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check233_1 : Done 3113510400 310 13 233 1 :=
  finish (rs:=row233_1) (by decide) (by decide) (consOK (r:=⟨b13,p231⟩) atlas13 o231 (consOK (r:=⟨b14,p232⟩) atlas14 o232 (consOK (r:=⟨b15,p233⟩) atlas15 o233 (consOK (r:=⟨b16,p234⟩) atlas16 o234 (consOK (r:=⟨b17,p235⟩) atlas17 o235 nilOK))))) (by decide +kernel)
def row234_0 : List Row := [⟨b03,p232⟩,⟨b04,p233⟩,⟨b05,p234⟩,⟨b06,p235⟩,⟨b07,p236⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check234_0 : Done 3113510400 310 13 234 0 :=
  finish (rs:=row234_0) (by decide) (by decide) (consOK (r:=⟨b03,p232⟩) atlas03 o232 (consOK (r:=⟨b04,p233⟩) atlas04 o233 (consOK (r:=⟨b05,p234⟩) atlas05 o234 (consOK (r:=⟨b06,p235⟩) atlas06 o235 (consOK (r:=⟨b07,p236⟩) atlas07 o236 nilOK))))) (by decide +kernel)
def row234_1 : List Row := [⟨b13,p232⟩,⟨b14,p233⟩,⟨b15,p234⟩,⟨b16,p235⟩,⟨b17,p236⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check234_1 : Done 3113510400 310 13 234 1 :=
  finish (rs:=row234_1) (by decide) (by decide) (consOK (r:=⟨b13,p232⟩) atlas13 o232 (consOK (r:=⟨b14,p233⟩) atlas14 o233 (consOK (r:=⟨b15,p234⟩) atlas15 o234 (consOK (r:=⟨b16,p235⟩) atlas16 o235 (consOK (r:=⟨b17,p236⟩) atlas17 o236 nilOK))))) (by decide +kernel)
def row235_0 : List Row := [⟨b03,p233⟩,⟨b04,p234⟩,⟨b05,p235⟩,⟨b06,p236⟩,⟨b07,p237⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check235_0 : Done 3113510400 310 13 235 0 :=
  finish (rs:=row235_0) (by decide) (by decide) (consOK (r:=⟨b03,p233⟩) atlas03 o233 (consOK (r:=⟨b04,p234⟩) atlas04 o234 (consOK (r:=⟨b05,p235⟩) atlas05 o235 (consOK (r:=⟨b06,p236⟩) atlas06 o236 (consOK (r:=⟨b07,p237⟩) atlas07 o237 nilOK))))) (by decide +kernel)
def row235_1 : List Row := [⟨b13,p233⟩,⟨b14,p234⟩,⟨b15,p235⟩,⟨b16,p236⟩,⟨b17,p237⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check235_1 : Done 3113510400 310 13 235 1 :=
  finish (rs:=row235_1) (by decide) (by decide) (consOK (r:=⟨b13,p233⟩) atlas13 o233 (consOK (r:=⟨b14,p234⟩) atlas14 o234 (consOK (r:=⟨b15,p235⟩) atlas15 o235 (consOK (r:=⟨b16,p236⟩) atlas16 o236 (consOK (r:=⟨b17,p237⟩) atlas17 o237 nilOK))))) (by decide +kernel)
def row236_0 : List Row := [⟨b03,p234⟩,⟨b04,p235⟩,⟨b05,p236⟩,⟨b06,p237⟩,⟨b07,p238⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check236_0 : Done 3113510400 310 13 236 0 :=
  finish (rs:=row236_0) (by decide) (by decide) (consOK (r:=⟨b03,p234⟩) atlas03 o234 (consOK (r:=⟨b04,p235⟩) atlas04 o235 (consOK (r:=⟨b05,p236⟩) atlas05 o236 (consOK (r:=⟨b06,p237⟩) atlas06 o237 (consOK (r:=⟨b07,p238⟩) atlas07 o238 nilOK))))) (by decide +kernel)
def row236_1 : List Row := [⟨b13,p234⟩,⟨b14,p235⟩,⟨b15,p236⟩,⟨b16,p237⟩,⟨b17,p238⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check236_1 : Done 3113510400 310 13 236 1 :=
  finish (rs:=row236_1) (by decide) (by decide) (consOK (r:=⟨b13,p234⟩) atlas13 o234 (consOK (r:=⟨b14,p235⟩) atlas14 o235 (consOK (r:=⟨b15,p236⟩) atlas15 o236 (consOK (r:=⟨b16,p237⟩) atlas16 o237 (consOK (r:=⟨b17,p238⟩) atlas17 o238 nilOK))))) (by decide +kernel)
def row237_0 : List Row := [⟨b03,p235⟩,⟨b04,p236⟩,⟨b05,p237⟩,⟨b06,p238⟩,⟨b07,p239⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check237_0 : Done 3113510400 310 13 237 0 :=
  finish (rs:=row237_0) (by decide) (by decide) (consOK (r:=⟨b03,p235⟩) atlas03 o235 (consOK (r:=⟨b04,p236⟩) atlas04 o236 (consOK (r:=⟨b05,p237⟩) atlas05 o237 (consOK (r:=⟨b06,p238⟩) atlas06 o238 (consOK (r:=⟨b07,p239⟩) atlas07 o239 nilOK))))) (by decide +kernel)
def row237_1 : List Row := [⟨b13,p235⟩,⟨b14,p236⟩,⟨b15,p237⟩,⟨b16,p238⟩,⟨b17,p239⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check237_1 : Done 3113510400 310 13 237 1 :=
  finish (rs:=row237_1) (by decide) (by decide) (consOK (r:=⟨b13,p235⟩) atlas13 o235 (consOK (r:=⟨b14,p236⟩) atlas14 o236 (consOK (r:=⟨b15,p237⟩) atlas15 o237 (consOK (r:=⟨b16,p238⟩) atlas16 o238 (consOK (r:=⟨b17,p239⟩) atlas17 o239 nilOK))))) (by decide +kernel)
def row238_0 : List Row := [⟨b03,p236⟩,⟨b04,p237⟩,⟨b05,p238⟩,⟨b06,p239⟩,⟨b07,p240⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check238_0 : Done 3113510400 310 13 238 0 :=
  finish (rs:=row238_0) (by decide) (by decide) (consOK (r:=⟨b03,p236⟩) atlas03 o236 (consOK (r:=⟨b04,p237⟩) atlas04 o237 (consOK (r:=⟨b05,p238⟩) atlas05 o238 (consOK (r:=⟨b06,p239⟩) atlas06 o239 (consOK (r:=⟨b07,p240⟩) atlas07 o240 nilOK))))) (by decide +kernel)
def row238_1 : List Row := [⟨b13,p236⟩,⟨b14,p237⟩,⟨b15,p238⟩,⟨b16,p239⟩,⟨b17,p240⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check238_1 : Done 3113510400 310 13 238 1 :=
  finish (rs:=row238_1) (by decide) (by decide) (consOK (r:=⟨b13,p236⟩) atlas13 o236 (consOK (r:=⟨b14,p237⟩) atlas14 o237 (consOK (r:=⟨b15,p238⟩) atlas15 o238 (consOK (r:=⟨b16,p239⟩) atlas16 o239 (consOK (r:=⟨b17,p240⟩) atlas17 o240 nilOK))))) (by decide +kernel)
def row239_0 : List Row := [⟨b03,p237⟩,⟨b04,p238⟩,⟨b05,p239⟩,⟨b06,p240⟩,⟨b07,p241⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check239_0 : Done 3113510400 310 13 239 0 :=
  finish (rs:=row239_0) (by decide) (by decide) (consOK (r:=⟨b03,p237⟩) atlas03 o237 (consOK (r:=⟨b04,p238⟩) atlas04 o238 (consOK (r:=⟨b05,p239⟩) atlas05 o239 (consOK (r:=⟨b06,p240⟩) atlas06 o240 (consOK (r:=⟨b07,p241⟩) atlas07 o241 nilOK))))) (by decide +kernel)
def row239_1 : List Row := [⟨b13,p237⟩,⟨b14,p238⟩,⟨b15,p239⟩,⟨b16,p240⟩,⟨b17,p241⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check239_1 : Done 3113510400 310 13 239 1 :=
  finish (rs:=row239_1) (by decide) (by decide) (consOK (r:=⟨b13,p237⟩) atlas13 o237 (consOK (r:=⟨b14,p238⟩) atlas14 o238 (consOK (r:=⟨b15,p239⟩) atlas15 o239 (consOK (r:=⟨b16,p240⟩) atlas16 o240 (consOK (r:=⟨b17,p241⟩) atlas17 o241 nilOK))))) (by decide +kernel)
def row240_0 : List Row := [⟨b03,p238⟩,⟨b04,p239⟩,⟨b05,p240⟩,⟨b06,p241⟩,⟨b07,p242⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check240_0 : Done 3113510400 310 13 240 0 :=
  finish (rs:=row240_0) (by decide) (by decide) (consOK (r:=⟨b03,p238⟩) atlas03 o238 (consOK (r:=⟨b04,p239⟩) atlas04 o239 (consOK (r:=⟨b05,p240⟩) atlas05 o240 (consOK (r:=⟨b06,p241⟩) atlas06 o241 (consOK (r:=⟨b07,p242⟩) atlas07 o242 nilOK))))) (by decide +kernel)
def row240_1 : List Row := [⟨b13,p238⟩,⟨b14,p239⟩,⟨b15,p240⟩,⟨b16,p241⟩,⟨b17,p242⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check240_1 : Done 3113510400 310 13 240 1 :=
  finish (rs:=row240_1) (by decide) (by decide) (consOK (r:=⟨b13,p238⟩) atlas13 o238 (consOK (r:=⟨b14,p239⟩) atlas14 o239 (consOK (r:=⟨b15,p240⟩) atlas15 o240 (consOK (r:=⟨b16,p241⟩) atlas16 o241 (consOK (r:=⟨b17,p242⟩) atlas17 o242 nilOK))))) (by decide +kernel)
def row241_0 : List Row := [⟨b03,p239⟩,⟨b04,p240⟩,⟨b05,p241⟩,⟨b06,p242⟩,⟨b07,p243⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check241_0 : Done 3113510400 310 13 241 0 :=
  finish (rs:=row241_0) (by decide) (by decide) (consOK (r:=⟨b03,p239⟩) atlas03 o239 (consOK (r:=⟨b04,p240⟩) atlas04 o240 (consOK (r:=⟨b05,p241⟩) atlas05 o241 (consOK (r:=⟨b06,p242⟩) atlas06 o242 (consOK (r:=⟨b07,p243⟩) atlas07 o243 nilOK))))) (by decide +kernel)
def row241_1 : List Row := [⟨b13,p239⟩,⟨b14,p240⟩,⟨b15,p241⟩,⟨b16,p242⟩,⟨b17,p243⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check241_1 : Done 3113510400 310 13 241 1 :=
  finish (rs:=row241_1) (by decide) (by decide) (consOK (r:=⟨b13,p239⟩) atlas13 o239 (consOK (r:=⟨b14,p240⟩) atlas14 o240 (consOK (r:=⟨b15,p241⟩) atlas15 o241 (consOK (r:=⟨b16,p242⟩) atlas16 o242 (consOK (r:=⟨b17,p243⟩) atlas17 o243 nilOK))))) (by decide +kernel)
def row242_0 : List Row := [⟨b03,p240⟩,⟨b04,p241⟩,⟨b05,p242⟩,⟨b06,p243⟩,⟨b07,p244⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check242_0 : Done 3113510400 310 13 242 0 :=
  finish (rs:=row242_0) (by decide) (by decide) (consOK (r:=⟨b03,p240⟩) atlas03 o240 (consOK (r:=⟨b04,p241⟩) atlas04 o241 (consOK (r:=⟨b05,p242⟩) atlas05 o242 (consOK (r:=⟨b06,p243⟩) atlas06 o243 (consOK (r:=⟨b07,p244⟩) atlas07 o244 nilOK))))) (by decide +kernel)
def row242_1 : List Row := [⟨b13,p240⟩,⟨b14,p241⟩,⟨b15,p242⟩,⟨b16,p243⟩,⟨b17,p244⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check242_1 : Done 3113510400 310 13 242 1 :=
  finish (rs:=row242_1) (by decide) (by decide) (consOK (r:=⟨b13,p240⟩) atlas13 o240 (consOK (r:=⟨b14,p241⟩) atlas14 o241 (consOK (r:=⟨b15,p242⟩) atlas15 o242 (consOK (r:=⟨b16,p243⟩) atlas16 o243 (consOK (r:=⟨b17,p244⟩) atlas17 o244 nilOK))))) (by decide +kernel)
def row243_0 : List Row := [⟨b03,p241⟩,⟨b04,p242⟩,⟨b05,p243⟩,⟨b06,p244⟩,⟨b07,p245⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check243_0 : Done 3113510400 310 13 243 0 :=
  finish (rs:=row243_0) (by decide) (by decide) (consOK (r:=⟨b03,p241⟩) atlas03 o241 (consOK (r:=⟨b04,p242⟩) atlas04 o242 (consOK (r:=⟨b05,p243⟩) atlas05 o243 (consOK (r:=⟨b06,p244⟩) atlas06 o244 (consOK (r:=⟨b07,p245⟩) atlas07 o245 nilOK))))) (by decide +kernel)
def row243_1 : List Row := [⟨b13,p241⟩,⟨b14,p242⟩,⟨b15,p243⟩,⟨b16,p244⟩,⟨b17,p245⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check243_1 : Done 3113510400 310 13 243 1 :=
  finish (rs:=row243_1) (by decide) (by decide) (consOK (r:=⟨b13,p241⟩) atlas13 o241 (consOK (r:=⟨b14,p242⟩) atlas14 o242 (consOK (r:=⟨b15,p243⟩) atlas15 o243 (consOK (r:=⟨b16,p244⟩) atlas16 o244 (consOK (r:=⟨b17,p245⟩) atlas17 o245 nilOK))))) (by decide +kernel)
def row244_0 : List Row := [⟨b03,p242⟩,⟨b04,p243⟩,⟨b05,p244⟩,⟨b06,p245⟩,⟨b07,p246⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check244_0 : Done 3113510400 310 13 244 0 :=
  finish (rs:=row244_0) (by decide) (by decide) (consOK (r:=⟨b03,p242⟩) atlas03 o242 (consOK (r:=⟨b04,p243⟩) atlas04 o243 (consOK (r:=⟨b05,p244⟩) atlas05 o244 (consOK (r:=⟨b06,p245⟩) atlas06 o245 (consOK (r:=⟨b07,p246⟩) atlas07 o246 nilOK))))) (by decide +kernel)
def row244_1 : List Row := [⟨b13,p242⟩,⟨b14,p243⟩,⟨b15,p244⟩,⟨b16,p245⟩,⟨b17,p246⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check244_1 : Done 3113510400 310 13 244 1 :=
  finish (rs:=row244_1) (by decide) (by decide) (consOK (r:=⟨b13,p242⟩) atlas13 o242 (consOK (r:=⟨b14,p243⟩) atlas14 o243 (consOK (r:=⟨b15,p244⟩) atlas15 o244 (consOK (r:=⟨b16,p245⟩) atlas16 o245 (consOK (r:=⟨b17,p246⟩) atlas17 o246 nilOK))))) (by decide +kernel)
def row245_0 : List Row := [⟨b03,p243⟩,⟨b04,p244⟩,⟨b05,p245⟩,⟨b06,p246⟩,⟨b07,p247⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check245_0 : Done 3113510400 310 13 245 0 :=
  finish (rs:=row245_0) (by decide) (by decide) (consOK (r:=⟨b03,p243⟩) atlas03 o243 (consOK (r:=⟨b04,p244⟩) atlas04 o244 (consOK (r:=⟨b05,p245⟩) atlas05 o245 (consOK (r:=⟨b06,p246⟩) atlas06 o246 (consOK (r:=⟨b07,p247⟩) atlas07 o247 nilOK))))) (by decide +kernel)
def row245_1 : List Row := [⟨b13,p243⟩,⟨b14,p244⟩,⟨b15,p245⟩,⟨b16,p246⟩,⟨b17,p247⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check245_1 : Done 3113510400 310 13 245 1 :=
  finish (rs:=row245_1) (by decide) (by decide) (consOK (r:=⟨b13,p243⟩) atlas13 o243 (consOK (r:=⟨b14,p244⟩) atlas14 o244 (consOK (r:=⟨b15,p245⟩) atlas15 o245 (consOK (r:=⟨b16,p246⟩) atlas16 o246 (consOK (r:=⟨b17,p247⟩) atlas17 o247 nilOK))))) (by decide +kernel)
def row246_0 : List Row := [⟨b03,p244⟩,⟨b04,p245⟩,⟨b05,p246⟩,⟨b06,p247⟩,⟨b07,p248⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check246_0 : Done 3113510400 310 13 246 0 :=
  finish (rs:=row246_0) (by decide) (by decide) (consOK (r:=⟨b03,p244⟩) atlas03 o244 (consOK (r:=⟨b04,p245⟩) atlas04 o245 (consOK (r:=⟨b05,p246⟩) atlas05 o246 (consOK (r:=⟨b06,p247⟩) atlas06 o247 (consOK (r:=⟨b07,p248⟩) atlas07 o248 nilOK))))) (by decide +kernel)
def row246_1 : List Row := [⟨b13,p244⟩,⟨b14,p245⟩,⟨b15,p246⟩,⟨b16,p247⟩,⟨b17,p248⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check246_1 : Done 3113510400 310 13 246 1 :=
  finish (rs:=row246_1) (by decide) (by decide) (consOK (r:=⟨b13,p244⟩) atlas13 o244 (consOK (r:=⟨b14,p245⟩) atlas14 o245 (consOK (r:=⟨b15,p246⟩) atlas15 o246 (consOK (r:=⟨b16,p247⟩) atlas16 o247 (consOK (r:=⟨b17,p248⟩) atlas17 o248 nilOK))))) (by decide +kernel)
def row247_0 : List Row := [⟨b03,p245⟩,⟨b04,p246⟩,⟨b05,p247⟩,⟨b06,p248⟩,⟨b07,p249⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check247_0 : Done 3113510400 310 13 247 0 :=
  finish (rs:=row247_0) (by decide) (by decide) (consOK (r:=⟨b03,p245⟩) atlas03 o245 (consOK (r:=⟨b04,p246⟩) atlas04 o246 (consOK (r:=⟨b05,p247⟩) atlas05 o247 (consOK (r:=⟨b06,p248⟩) atlas06 o248 (consOK (r:=⟨b07,p249⟩) atlas07 o249 nilOK))))) (by decide +kernel)
def row247_1 : List Row := [⟨b13,p245⟩,⟨b14,p246⟩,⟨b15,p247⟩,⟨b16,p248⟩,⟨b17,p249⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check247_1 : Done 3113510400 310 13 247 1 :=
  finish (rs:=row247_1) (by decide) (by decide) (consOK (r:=⟨b13,p245⟩) atlas13 o245 (consOK (r:=⟨b14,p246⟩) atlas14 o246 (consOK (r:=⟨b15,p247⟩) atlas15 o247 (consOK (r:=⟨b16,p248⟩) atlas16 o248 (consOK (r:=⟨b17,p249⟩) atlas17 o249 nilOK))))) (by decide +kernel)
def row248_0 : List Row := [⟨b03,p246⟩,⟨b04,p247⟩,⟨b05,p248⟩,⟨b06,p249⟩,⟨b07,p250⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check248_0 : Done 3113510400 310 13 248 0 :=
  finish (rs:=row248_0) (by decide) (by decide) (consOK (r:=⟨b03,p246⟩) atlas03 o246 (consOK (r:=⟨b04,p247⟩) atlas04 o247 (consOK (r:=⟨b05,p248⟩) atlas05 o248 (consOK (r:=⟨b06,p249⟩) atlas06 o249 (consOK (r:=⟨b07,p250⟩) atlas07 o250 nilOK))))) (by decide +kernel)
def row248_1 : List Row := [⟨b13,p246⟩,⟨b14,p247⟩,⟨b15,p248⟩,⟨b16,p249⟩,⟨b17,p250⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check248_1 : Done 3113510400 310 13 248 1 :=
  finish (rs:=row248_1) (by decide) (by decide) (consOK (r:=⟨b13,p246⟩) atlas13 o246 (consOK (r:=⟨b14,p247⟩) atlas14 o247 (consOK (r:=⟨b15,p248⟩) atlas15 o248 (consOK (r:=⟨b16,p249⟩) atlas16 o249 (consOK (r:=⟨b17,p250⟩) atlas17 o250 nilOK))))) (by decide +kernel)
def row249_0 : List Row := [⟨b03,p247⟩,⟨b04,p248⟩,⟨b05,p249⟩,⟨b06,p250⟩,⟨b07,p251⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check249_0 : Done 3113510400 310 13 249 0 :=
  finish (rs:=row249_0) (by decide) (by decide) (consOK (r:=⟨b03,p247⟩) atlas03 o247 (consOK (r:=⟨b04,p248⟩) atlas04 o248 (consOK (r:=⟨b05,p249⟩) atlas05 o249 (consOK (r:=⟨b06,p250⟩) atlas06 o250 (consOK (r:=⟨b07,p251⟩) atlas07 o251 nilOK))))) (by decide +kernel)
def row249_1 : List Row := [⟨b13,p247⟩,⟨b14,p248⟩,⟨b15,p249⟩,⟨b16,p250⟩,⟨b17,p251⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check249_1 : Done 3113510400 310 13 249 1 :=
  finish (rs:=row249_1) (by decide) (by decide) (consOK (r:=⟨b13,p247⟩) atlas13 o247 (consOK (r:=⟨b14,p248⟩) atlas14 o248 (consOK (r:=⟨b15,p249⟩) atlas15 o249 (consOK (r:=⟨b16,p250⟩) atlas16 o250 (consOK (r:=⟨b17,p251⟩) atlas17 o251 nilOK))))) (by decide +kernel)
def row250_0 : List Row := [⟨b03,p248⟩,⟨b04,p249⟩,⟨b05,p250⟩,⟨b06,p251⟩,⟨b07,p252⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check250_0 : Done 3113510400 310 13 250 0 :=
  finish (rs:=row250_0) (by decide) (by decide) (consOK (r:=⟨b03,p248⟩) atlas03 o248 (consOK (r:=⟨b04,p249⟩) atlas04 o249 (consOK (r:=⟨b05,p250⟩) atlas05 o250 (consOK (r:=⟨b06,p251⟩) atlas06 o251 (consOK (r:=⟨b07,p252⟩) atlas07 o252 nilOK))))) (by decide +kernel)
def row250_1 : List Row := [⟨b13,p248⟩,⟨b14,p249⟩,⟨b15,p250⟩,⟨b16,p251⟩,⟨b17,p252⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check250_1 : Done 3113510400 310 13 250 1 :=
  finish (rs:=row250_1) (by decide) (by decide) (consOK (r:=⟨b13,p248⟩) atlas13 o248 (consOK (r:=⟨b14,p249⟩) atlas14 o249 (consOK (r:=⟨b15,p250⟩) atlas15 o250 (consOK (r:=⟨b16,p251⟩) atlas16 o251 (consOK (r:=⟨b17,p252⟩) atlas17 o252 nilOK))))) (by decide +kernel)
def row251_0 : List Row := [⟨b03,p249⟩,⟨b04,p250⟩,⟨b05,p251⟩,⟨b06,p252⟩,⟨b07,p253⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check251_0 : Done 3113510400 310 13 251 0 :=
  finish (rs:=row251_0) (by decide) (by decide) (consOK (r:=⟨b03,p249⟩) atlas03 o249 (consOK (r:=⟨b04,p250⟩) atlas04 o250 (consOK (r:=⟨b05,p251⟩) atlas05 o251 (consOK (r:=⟨b06,p252⟩) atlas06 o252 (consOK (r:=⟨b07,p253⟩) atlas07 o253 nilOK))))) (by decide +kernel)
def row251_1 : List Row := [⟨b13,p249⟩,⟨b14,p250⟩,⟨b15,p251⟩,⟨b16,p252⟩,⟨b17,p253⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check251_1 : Done 3113510400 310 13 251 1 :=
  finish (rs:=row251_1) (by decide) (by decide) (consOK (r:=⟨b13,p249⟩) atlas13 o249 (consOK (r:=⟨b14,p250⟩) atlas14 o250 (consOK (r:=⟨b15,p251⟩) atlas15 o251 (consOK (r:=⟨b16,p252⟩) atlas16 o252 (consOK (r:=⟨b17,p253⟩) atlas17 o253 nilOK))))) (by decide +kernel)
def row252_0 : List Row := [⟨b03,p250⟩,⟨b04,p251⟩,⟨b05,p252⟩,⟨b06,p253⟩,⟨b07,p254⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check252_0 : Done 3113510400 310 13 252 0 :=
  finish (rs:=row252_0) (by decide) (by decide) (consOK (r:=⟨b03,p250⟩) atlas03 o250 (consOK (r:=⟨b04,p251⟩) atlas04 o251 (consOK (r:=⟨b05,p252⟩) atlas05 o252 (consOK (r:=⟨b06,p253⟩) atlas06 o253 (consOK (r:=⟨b07,p254⟩) atlas07 o254 nilOK))))) (by decide +kernel)
def row252_1 : List Row := [⟨b13,p250⟩,⟨b14,p251⟩,⟨b15,p252⟩,⟨b16,p253⟩,⟨b17,p254⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check252_1 : Done 3113510400 310 13 252 1 :=
  finish (rs:=row252_1) (by decide) (by decide) (consOK (r:=⟨b13,p250⟩) atlas13 o250 (consOK (r:=⟨b14,p251⟩) atlas14 o251 (consOK (r:=⟨b15,p252⟩) atlas15 o252 (consOK (r:=⟨b16,p253⟩) atlas16 o253 (consOK (r:=⟨b17,p254⟩) atlas17 o254 nilOK))))) (by decide +kernel)
def row253_0 : List Row := [⟨b03,p251⟩,⟨b04,p252⟩,⟨b05,p253⟩,⟨b06,p254⟩,⟨b07,p255⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check253_0 : Done 3113510400 310 13 253 0 :=
  finish (rs:=row253_0) (by decide) (by decide) (consOK (r:=⟨b03,p251⟩) atlas03 o251 (consOK (r:=⟨b04,p252⟩) atlas04 o252 (consOK (r:=⟨b05,p253⟩) atlas05 o253 (consOK (r:=⟨b06,p254⟩) atlas06 o254 (consOK (r:=⟨b07,p255⟩) atlas07 o255 nilOK))))) (by decide +kernel)
def row253_1 : List Row := [⟨b13,p251⟩,⟨b14,p252⟩,⟨b15,p253⟩,⟨b16,p254⟩,⟨b17,p255⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check253_1 : Done 3113510400 310 13 253 1 :=
  finish (rs:=row253_1) (by decide) (by decide) (consOK (r:=⟨b13,p251⟩) atlas13 o251 (consOK (r:=⟨b14,p252⟩) atlas14 o252 (consOK (r:=⟨b15,p253⟩) atlas15 o253 (consOK (r:=⟨b16,p254⟩) atlas16 o254 (consOK (r:=⟨b17,p255⟩) atlas17 o255 nilOK))))) (by decide +kernel)
def row254_0 : List Row := [⟨b03,p252⟩,⟨b04,p253⟩,⟨b05,p254⟩,⟨b06,p255⟩,⟨b07,p256⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check254_0 : Done 3113510400 310 13 254 0 :=
  finish (rs:=row254_0) (by decide) (by decide) (consOK (r:=⟨b03,p252⟩) atlas03 o252 (consOK (r:=⟨b04,p253⟩) atlas04 o253 (consOK (r:=⟨b05,p254⟩) atlas05 o254 (consOK (r:=⟨b06,p255⟩) atlas06 o255 (consOK (r:=⟨b07,p256⟩) atlas07 o256 nilOK))))) (by decide +kernel)
def row254_1 : List Row := [⟨b13,p252⟩,⟨b14,p253⟩,⟨b15,p254⟩,⟨b16,p255⟩,⟨b17,p256⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check254_1 : Done 3113510400 310 13 254 1 :=
  finish (rs:=row254_1) (by decide) (by decide) (consOK (r:=⟨b13,p252⟩) atlas13 o252 (consOK (r:=⟨b14,p253⟩) atlas14 o253 (consOK (r:=⟨b15,p254⟩) atlas15 o254 (consOK (r:=⟨b16,p255⟩) atlas16 o255 (consOK (r:=⟨b17,p256⟩) atlas17 o256 nilOK))))) (by decide +kernel)
def row255_0 : List Row := [⟨b03,p253⟩,⟨b04,p254⟩,⟨b05,p255⟩,⟨b06,p256⟩,⟨b07,p257⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check255_0 : Done 3113510400 310 13 255 0 :=
  finish (rs:=row255_0) (by decide) (by decide) (consOK (r:=⟨b03,p253⟩) atlas03 o253 (consOK (r:=⟨b04,p254⟩) atlas04 o254 (consOK (r:=⟨b05,p255⟩) atlas05 o255 (consOK (r:=⟨b06,p256⟩) atlas06 o256 (consOK (r:=⟨b07,p257⟩) atlas07 o257 nilOK))))) (by decide +kernel)
def row255_1 : List Row := [⟨b13,p253⟩,⟨b14,p254⟩,⟨b15,p255⟩,⟨b16,p256⟩,⟨b17,p257⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check255_1 : Done 3113510400 310 13 255 1 :=
  finish (rs:=row255_1) (by decide) (by decide) (consOK (r:=⟨b13,p253⟩) atlas13 o253 (consOK (r:=⟨b14,p254⟩) atlas14 o254 (consOK (r:=⟨b15,p255⟩) atlas15 o255 (consOK (r:=⟨b16,p256⟩) atlas16 o256 (consOK (r:=⟨b17,p257⟩) atlas17 o257 nilOK))))) (by decide +kernel)
def row256_0 : List Row := [⟨b03,p254⟩,⟨b04,p255⟩,⟨b05,p256⟩,⟨b06,p257⟩,⟨b07,p258⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check256_0 : Done 3113510400 310 13 256 0 :=
  finish (rs:=row256_0) (by decide) (by decide) (consOK (r:=⟨b03,p254⟩) atlas03 o254 (consOK (r:=⟨b04,p255⟩) atlas04 o255 (consOK (r:=⟨b05,p256⟩) atlas05 o256 (consOK (r:=⟨b06,p257⟩) atlas06 o257 (consOK (r:=⟨b07,p258⟩) atlas07 o258 nilOK))))) (by decide +kernel)
def row256_1 : List Row := [⟨b13,p254⟩,⟨b14,p255⟩,⟨b15,p256⟩,⟨b16,p257⟩,⟨b17,p258⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check256_1 : Done 3113510400 310 13 256 1 :=
  finish (rs:=row256_1) (by decide) (by decide) (consOK (r:=⟨b13,p254⟩) atlas13 o254 (consOK (r:=⟨b14,p255⟩) atlas14 o255 (consOK (r:=⟨b15,p256⟩) atlas15 o256 (consOK (r:=⟨b16,p257⟩) atlas16 o257 (consOK (r:=⟨b17,p258⟩) atlas17 o258 nilOK))))) (by decide +kernel)
def row257_0 : List Row := [⟨b03,p255⟩,⟨b04,p256⟩,⟨b05,p257⟩,⟨b06,p258⟩,⟨b07,p259⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check257_0 : Done 3113510400 310 13 257 0 :=
  finish (rs:=row257_0) (by decide) (by decide) (consOK (r:=⟨b03,p255⟩) atlas03 o255 (consOK (r:=⟨b04,p256⟩) atlas04 o256 (consOK (r:=⟨b05,p257⟩) atlas05 o257 (consOK (r:=⟨b06,p258⟩) atlas06 o258 (consOK (r:=⟨b07,p259⟩) atlas07 o259 nilOK))))) (by decide +kernel)
def row257_1 : List Row := [⟨b13,p255⟩,⟨b14,p256⟩,⟨b15,p257⟩,⟨b16,p258⟩,⟨b17,p259⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check257_1 : Done 3113510400 310 13 257 1 :=
  finish (rs:=row257_1) (by decide) (by decide) (consOK (r:=⟨b13,p255⟩) atlas13 o255 (consOK (r:=⟨b14,p256⟩) atlas14 o256 (consOK (r:=⟨b15,p257⟩) atlas15 o257 (consOK (r:=⟨b16,p258⟩) atlas16 o258 (consOK (r:=⟨b17,p259⟩) atlas17 o259 nilOK))))) (by decide +kernel)
def row258_0 : List Row := [⟨b03,p256⟩,⟨b04,p257⟩,⟨b05,p258⟩,⟨b06,p259⟩,⟨b07,p260⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check258_0 : Done 3113510400 310 13 258 0 :=
  finish (rs:=row258_0) (by decide) (by decide) (consOK (r:=⟨b03,p256⟩) atlas03 o256 (consOK (r:=⟨b04,p257⟩) atlas04 o257 (consOK (r:=⟨b05,p258⟩) atlas05 o258 (consOK (r:=⟨b06,p259⟩) atlas06 o259 (consOK (r:=⟨b07,p260⟩) atlas07 o260 nilOK))))) (by decide +kernel)
def row258_1 : List Row := [⟨b13,p256⟩,⟨b14,p257⟩,⟨b15,p258⟩,⟨b16,p259⟩,⟨b17,p260⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check258_1 : Done 3113510400 310 13 258 1 :=
  finish (rs:=row258_1) (by decide) (by decide) (consOK (r:=⟨b13,p256⟩) atlas13 o256 (consOK (r:=⟨b14,p257⟩) atlas14 o257 (consOK (r:=⟨b15,p258⟩) atlas15 o258 (consOK (r:=⟨b16,p259⟩) atlas16 o259 (consOK (r:=⟨b17,p260⟩) atlas17 o260 nilOK))))) (by decide +kernel)
def row259_0 : List Row := [⟨b03,p257⟩,⟨b04,p258⟩,⟨b05,p259⟩,⟨b06,p260⟩,⟨b07,p261⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check259_0 : Done 3113510400 310 13 259 0 :=
  finish (rs:=row259_0) (by decide) (by decide) (consOK (r:=⟨b03,p257⟩) atlas03 o257 (consOK (r:=⟨b04,p258⟩) atlas04 o258 (consOK (r:=⟨b05,p259⟩) atlas05 o259 (consOK (r:=⟨b06,p260⟩) atlas06 o260 (consOK (r:=⟨b07,p261⟩) atlas07 o261 nilOK))))) (by decide +kernel)
def row259_1 : List Row := [⟨b13,p257⟩,⟨b14,p258⟩,⟨b15,p259⟩,⟨b16,p260⟩,⟨b17,p261⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check259_1 : Done 3113510400 310 13 259 1 :=
  finish (rs:=row259_1) (by decide) (by decide) (consOK (r:=⟨b13,p257⟩) atlas13 o257 (consOK (r:=⟨b14,p258⟩) atlas14 o258 (consOK (r:=⟨b15,p259⟩) atlas15 o259 (consOK (r:=⟨b16,p260⟩) atlas16 o260 (consOK (r:=⟨b17,p261⟩) atlas17 o261 nilOK))))) (by decide +kernel)
def row260_0 : List Row := [⟨b03,p258⟩,⟨b04,p259⟩,⟨b05,p260⟩,⟨b06,p261⟩,⟨b07,p262⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check260_0 : Done 3113510400 310 13 260 0 :=
  finish (rs:=row260_0) (by decide) (by decide) (consOK (r:=⟨b03,p258⟩) atlas03 o258 (consOK (r:=⟨b04,p259⟩) atlas04 o259 (consOK (r:=⟨b05,p260⟩) atlas05 o260 (consOK (r:=⟨b06,p261⟩) atlas06 o261 (consOK (r:=⟨b07,p262⟩) atlas07 o262 nilOK))))) (by decide +kernel)
def row260_1 : List Row := [⟨b13,p258⟩,⟨b14,p259⟩,⟨b15,p260⟩,⟨b16,p261⟩,⟨b17,p262⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check260_1 : Done 3113510400 310 13 260 1 :=
  finish (rs:=row260_1) (by decide) (by decide) (consOK (r:=⟨b13,p258⟩) atlas13 o258 (consOK (r:=⟨b14,p259⟩) atlas14 o259 (consOK (r:=⟨b15,p260⟩) atlas15 o260 (consOK (r:=⟨b16,p261⟩) atlas16 o261 (consOK (r:=⟨b17,p262⟩) atlas17 o262 nilOK))))) (by decide +kernel)
def row261_0 : List Row := [⟨b03,p259⟩,⟨b04,p260⟩,⟨b05,p261⟩,⟨b06,p262⟩,⟨b07,p263⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check261_0 : Done 3113510400 310 13 261 0 :=
  finish (rs:=row261_0) (by decide) (by decide) (consOK (r:=⟨b03,p259⟩) atlas03 o259 (consOK (r:=⟨b04,p260⟩) atlas04 o260 (consOK (r:=⟨b05,p261⟩) atlas05 o261 (consOK (r:=⟨b06,p262⟩) atlas06 o262 (consOK (r:=⟨b07,p263⟩) atlas07 o263 nilOK))))) (by decide +kernel)
def row261_1 : List Row := [⟨b13,p259⟩,⟨b14,p260⟩,⟨b15,p261⟩,⟨b16,p262⟩,⟨b17,p263⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check261_1 : Done 3113510400 310 13 261 1 :=
  finish (rs:=row261_1) (by decide) (by decide) (consOK (r:=⟨b13,p259⟩) atlas13 o259 (consOK (r:=⟨b14,p260⟩) atlas14 o260 (consOK (r:=⟨b15,p261⟩) atlas15 o261 (consOK (r:=⟨b16,p262⟩) atlas16 o262 (consOK (r:=⟨b17,p263⟩) atlas17 o263 nilOK))))) (by decide +kernel)
def row262_0 : List Row := [⟨b03,p260⟩,⟨b04,p261⟩,⟨b05,p262⟩,⟨b06,p263⟩,⟨b07,p264⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check262_0 : Done 3113510400 310 13 262 0 :=
  finish (rs:=row262_0) (by decide) (by decide) (consOK (r:=⟨b03,p260⟩) atlas03 o260 (consOK (r:=⟨b04,p261⟩) atlas04 o261 (consOK (r:=⟨b05,p262⟩) atlas05 o262 (consOK (r:=⟨b06,p263⟩) atlas06 o263 (consOK (r:=⟨b07,p264⟩) atlas07 o264 nilOK))))) (by decide +kernel)
def row262_1 : List Row := [⟨b13,p260⟩,⟨b14,p261⟩,⟨b15,p262⟩,⟨b16,p263⟩,⟨b17,p264⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check262_1 : Done 3113510400 310 13 262 1 :=
  finish (rs:=row262_1) (by decide) (by decide) (consOK (r:=⟨b13,p260⟩) atlas13 o260 (consOK (r:=⟨b14,p261⟩) atlas14 o261 (consOK (r:=⟨b15,p262⟩) atlas15 o262 (consOK (r:=⟨b16,p263⟩) atlas16 o263 (consOK (r:=⟨b17,p264⟩) atlas17 o264 nilOK))))) (by decide +kernel)
def row263_0 : List Row := [⟨b03,p261⟩,⟨b04,p262⟩,⟨b05,p263⟩,⟨b06,p264⟩,⟨b07,p265⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check263_0 : Done 3113510400 310 13 263 0 :=
  finish (rs:=row263_0) (by decide) (by decide) (consOK (r:=⟨b03,p261⟩) atlas03 o261 (consOK (r:=⟨b04,p262⟩) atlas04 o262 (consOK (r:=⟨b05,p263⟩) atlas05 o263 (consOK (r:=⟨b06,p264⟩) atlas06 o264 (consOK (r:=⟨b07,p265⟩) atlas07 o265 nilOK))))) (by decide +kernel)
def row263_1 : List Row := [⟨b13,p261⟩,⟨b14,p262⟩,⟨b15,p263⟩,⟨b16,p264⟩,⟨b17,p265⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check263_1 : Done 3113510400 310 13 263 1 :=
  finish (rs:=row263_1) (by decide) (by decide) (consOK (r:=⟨b13,p261⟩) atlas13 o261 (consOK (r:=⟨b14,p262⟩) atlas14 o262 (consOK (r:=⟨b15,p263⟩) atlas15 o263 (consOK (r:=⟨b16,p264⟩) atlas16 o264 (consOK (r:=⟨b17,p265⟩) atlas17 o265 nilOK))))) (by decide +kernel)
def row264_0 : List Row := [⟨b03,p262⟩,⟨b04,p263⟩,⟨b05,p264⟩,⟨b06,p265⟩,⟨b07,p266⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check264_0 : Done 3113510400 310 13 264 0 :=
  finish (rs:=row264_0) (by decide) (by decide) (consOK (r:=⟨b03,p262⟩) atlas03 o262 (consOK (r:=⟨b04,p263⟩) atlas04 o263 (consOK (r:=⟨b05,p264⟩) atlas05 o264 (consOK (r:=⟨b06,p265⟩) atlas06 o265 (consOK (r:=⟨b07,p266⟩) atlas07 o266 nilOK))))) (by decide +kernel)
def row264_1 : List Row := [⟨b13,p262⟩,⟨b14,p263⟩,⟨b15,p264⟩,⟨b16,p265⟩,⟨b17,p266⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check264_1 : Done 3113510400 310 13 264 1 :=
  finish (rs:=row264_1) (by decide) (by decide) (consOK (r:=⟨b13,p262⟩) atlas13 o262 (consOK (r:=⟨b14,p263⟩) atlas14 o263 (consOK (r:=⟨b15,p264⟩) atlas15 o264 (consOK (r:=⟨b16,p265⟩) atlas16 o265 (consOK (r:=⟨b17,p266⟩) atlas17 o266 nilOK))))) (by decide +kernel)
def row265_0 : List Row := [⟨b03,p263⟩,⟨b04,p264⟩,⟨b05,p265⟩,⟨b06,p266⟩,⟨b07,p267⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check265_0 : Done 3113510400 310 13 265 0 :=
  finish (rs:=row265_0) (by decide) (by decide) (consOK (r:=⟨b03,p263⟩) atlas03 o263 (consOK (r:=⟨b04,p264⟩) atlas04 o264 (consOK (r:=⟨b05,p265⟩) atlas05 o265 (consOK (r:=⟨b06,p266⟩) atlas06 o266 (consOK (r:=⟨b07,p267⟩) atlas07 o267 nilOK))))) (by decide +kernel)
def row265_1 : List Row := [⟨b13,p263⟩,⟨b14,p264⟩,⟨b15,p265⟩,⟨b16,p266⟩,⟨b17,p267⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check265_1 : Done 3113510400 310 13 265 1 :=
  finish (rs:=row265_1) (by decide) (by decide) (consOK (r:=⟨b13,p263⟩) atlas13 o263 (consOK (r:=⟨b14,p264⟩) atlas14 o264 (consOK (r:=⟨b15,p265⟩) atlas15 o265 (consOK (r:=⟨b16,p266⟩) atlas16 o266 (consOK (r:=⟨b17,p267⟩) atlas17 o267 nilOK))))) (by decide +kernel)
def row266_0 : List Row := [⟨b03,p264⟩,⟨b04,p265⟩,⟨b05,p266⟩,⟨b06,p267⟩,⟨b07,p268⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check266_0 : Done 3113510400 310 13 266 0 :=
  finish (rs:=row266_0) (by decide) (by decide) (consOK (r:=⟨b03,p264⟩) atlas03 o264 (consOK (r:=⟨b04,p265⟩) atlas04 o265 (consOK (r:=⟨b05,p266⟩) atlas05 o266 (consOK (r:=⟨b06,p267⟩) atlas06 o267 (consOK (r:=⟨b07,p268⟩) atlas07 o268 nilOK))))) (by decide +kernel)
def row266_1 : List Row := [⟨b13,p264⟩,⟨b14,p265⟩,⟨b15,p266⟩,⟨b16,p267⟩,⟨b17,p268⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check266_1 : Done 3113510400 310 13 266 1 :=
  finish (rs:=row266_1) (by decide) (by decide) (consOK (r:=⟨b13,p264⟩) atlas13 o264 (consOK (r:=⟨b14,p265⟩) atlas14 o265 (consOK (r:=⟨b15,p266⟩) atlas15 o266 (consOK (r:=⟨b16,p267⟩) atlas16 o267 (consOK (r:=⟨b17,p268⟩) atlas17 o268 nilOK))))) (by decide +kernel)
def row267_0 : List Row := [⟨b03,p265⟩,⟨b04,p266⟩,⟨b05,p267⟩,⟨b06,p268⟩,⟨b07,p269⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check267_0 : Done 3113510400 310 13 267 0 :=
  finish (rs:=row267_0) (by decide) (by decide) (consOK (r:=⟨b03,p265⟩) atlas03 o265 (consOK (r:=⟨b04,p266⟩) atlas04 o266 (consOK (r:=⟨b05,p267⟩) atlas05 o267 (consOK (r:=⟨b06,p268⟩) atlas06 o268 (consOK (r:=⟨b07,p269⟩) atlas07 o269 nilOK))))) (by decide +kernel)
def row267_1 : List Row := [⟨b13,p265⟩,⟨b14,p266⟩,⟨b15,p267⟩,⟨b16,p268⟩,⟨b17,p269⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check267_1 : Done 3113510400 310 13 267 1 :=
  finish (rs:=row267_1) (by decide) (by decide) (consOK (r:=⟨b13,p265⟩) atlas13 o265 (consOK (r:=⟨b14,p266⟩) atlas14 o266 (consOK (r:=⟨b15,p267⟩) atlas15 o267 (consOK (r:=⟨b16,p268⟩) atlas16 o268 (consOK (r:=⟨b17,p269⟩) atlas17 o269 nilOK))))) (by decide +kernel)
def row268_0 : List Row := [⟨b03,p266⟩,⟨b04,p267⟩,⟨b05,p268⟩,⟨b06,p269⟩,⟨b07,p270⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check268_0 : Done 3113510400 310 13 268 0 :=
  finish (rs:=row268_0) (by decide) (by decide) (consOK (r:=⟨b03,p266⟩) atlas03 o266 (consOK (r:=⟨b04,p267⟩) atlas04 o267 (consOK (r:=⟨b05,p268⟩) atlas05 o268 (consOK (r:=⟨b06,p269⟩) atlas06 o269 (consOK (r:=⟨b07,p270⟩) atlas07 o270 nilOK))))) (by decide +kernel)
def row268_1 : List Row := [⟨b13,p266⟩,⟨b14,p267⟩,⟨b15,p268⟩,⟨b16,p269⟩,⟨b17,p270⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check268_1 : Done 3113510400 310 13 268 1 :=
  finish (rs:=row268_1) (by decide) (by decide) (consOK (r:=⟨b13,p266⟩) atlas13 o266 (consOK (r:=⟨b14,p267⟩) atlas14 o267 (consOK (r:=⟨b15,p268⟩) atlas15 o268 (consOK (r:=⟨b16,p269⟩) atlas16 o269 (consOK (r:=⟨b17,p270⟩) atlas17 o270 nilOK))))) (by decide +kernel)
def row269_0 : List Row := [⟨b03,p267⟩,⟨b04,p268⟩,⟨b05,p269⟩,⟨b06,p270⟩,⟨b07,p271⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check269_0 : Done 3113510400 310 13 269 0 :=
  finish (rs:=row269_0) (by decide) (by decide) (consOK (r:=⟨b03,p267⟩) atlas03 o267 (consOK (r:=⟨b04,p268⟩) atlas04 o268 (consOK (r:=⟨b05,p269⟩) atlas05 o269 (consOK (r:=⟨b06,p270⟩) atlas06 o270 (consOK (r:=⟨b07,p271⟩) atlas07 o271 nilOK))))) (by decide +kernel)
def row269_1 : List Row := [⟨b13,p267⟩,⟨b14,p268⟩,⟨b15,p269⟩,⟨b16,p270⟩,⟨b17,p271⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check269_1 : Done 3113510400 310 13 269 1 :=
  finish (rs:=row269_1) (by decide) (by decide) (consOK (r:=⟨b13,p267⟩) atlas13 o267 (consOK (r:=⟨b14,p268⟩) atlas14 o268 (consOK (r:=⟨b15,p269⟩) atlas15 o269 (consOK (r:=⟨b16,p270⟩) atlas16 o270 (consOK (r:=⟨b17,p271⟩) atlas17 o271 nilOK))))) (by decide +kernel)
def row270_0 : List Row := [⟨b03,p268⟩,⟨b04,p269⟩,⟨b05,p270⟩,⟨b06,p271⟩,⟨b07,p272⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check270_0 : Done 3113510400 310 13 270 0 :=
  finish (rs:=row270_0) (by decide) (by decide) (consOK (r:=⟨b03,p268⟩) atlas03 o268 (consOK (r:=⟨b04,p269⟩) atlas04 o269 (consOK (r:=⟨b05,p270⟩) atlas05 o270 (consOK (r:=⟨b06,p271⟩) atlas06 o271 (consOK (r:=⟨b07,p272⟩) atlas07 o272 nilOK))))) (by decide +kernel)
def row270_1 : List Row := [⟨b13,p268⟩,⟨b14,p269⟩,⟨b15,p270⟩,⟨b16,p271⟩,⟨b17,p272⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check270_1 : Done 3113510400 310 13 270 1 :=
  finish (rs:=row270_1) (by decide) (by decide) (consOK (r:=⟨b13,p268⟩) atlas13 o268 (consOK (r:=⟨b14,p269⟩) atlas14 o269 (consOK (r:=⟨b15,p270⟩) atlas15 o270 (consOK (r:=⟨b16,p271⟩) atlas16 o271 (consOK (r:=⟨b17,p272⟩) atlas17 o272 nilOK))))) (by decide +kernel)
def row271_0 : List Row := [⟨b03,p269⟩,⟨b04,p270⟩,⟨b05,p271⟩,⟨b06,p272⟩,⟨b07,p273⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check271_0 : Done 3113510400 310 13 271 0 :=
  finish (rs:=row271_0) (by decide) (by decide) (consOK (r:=⟨b03,p269⟩) atlas03 o269 (consOK (r:=⟨b04,p270⟩) atlas04 o270 (consOK (r:=⟨b05,p271⟩) atlas05 o271 (consOK (r:=⟨b06,p272⟩) atlas06 o272 (consOK (r:=⟨b07,p273⟩) atlas07 o273 nilOK))))) (by decide +kernel)
def row271_1 : List Row := [⟨b13,p269⟩,⟨b14,p270⟩,⟨b15,p271⟩,⟨b16,p272⟩,⟨b17,p273⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check271_1 : Done 3113510400 310 13 271 1 :=
  finish (rs:=row271_1) (by decide) (by decide) (consOK (r:=⟨b13,p269⟩) atlas13 o269 (consOK (r:=⟨b14,p270⟩) atlas14 o270 (consOK (r:=⟨b15,p271⟩) atlas15 o271 (consOK (r:=⟨b16,p272⟩) atlas16 o272 (consOK (r:=⟨b17,p273⟩) atlas17 o273 nilOK))))) (by decide +kernel)
def row272_0 : List Row := [⟨b03,p270⟩,⟨b04,p271⟩,⟨b05,p272⟩,⟨b06,p273⟩,⟨b07,p274⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check272_0 : Done 3113510400 310 13 272 0 :=
  finish (rs:=row272_0) (by decide) (by decide) (consOK (r:=⟨b03,p270⟩) atlas03 o270 (consOK (r:=⟨b04,p271⟩) atlas04 o271 (consOK (r:=⟨b05,p272⟩) atlas05 o272 (consOK (r:=⟨b06,p273⟩) atlas06 o273 (consOK (r:=⟨b07,p274⟩) atlas07 o274 nilOK))))) (by decide +kernel)
def row272_1 : List Row := [⟨b13,p270⟩,⟨b14,p271⟩,⟨b15,p272⟩,⟨b16,p273⟩,⟨b17,p274⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check272_1 : Done 3113510400 310 13 272 1 :=
  finish (rs:=row272_1) (by decide) (by decide) (consOK (r:=⟨b13,p270⟩) atlas13 o270 (consOK (r:=⟨b14,p271⟩) atlas14 o271 (consOK (r:=⟨b15,p272⟩) atlas15 o272 (consOK (r:=⟨b16,p273⟩) atlas16 o273 (consOK (r:=⟨b17,p274⟩) atlas17 o274 nilOK))))) (by decide +kernel)
def row273_0 : List Row := [⟨b03,p271⟩,⟨b04,p272⟩,⟨b05,p273⟩,⟨b06,p274⟩,⟨b07,p275⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check273_0 : Done 3113510400 310 13 273 0 :=
  finish (rs:=row273_0) (by decide) (by decide) (consOK (r:=⟨b03,p271⟩) atlas03 o271 (consOK (r:=⟨b04,p272⟩) atlas04 o272 (consOK (r:=⟨b05,p273⟩) atlas05 o273 (consOK (r:=⟨b06,p274⟩) atlas06 o274 (consOK (r:=⟨b07,p275⟩) atlas07 o275 nilOK))))) (by decide +kernel)
def row273_1 : List Row := [⟨b13,p271⟩,⟨b14,p272⟩,⟨b15,p273⟩,⟨b16,p274⟩,⟨b17,p275⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check273_1 : Done 3113510400 310 13 273 1 :=
  finish (rs:=row273_1) (by decide) (by decide) (consOK (r:=⟨b13,p271⟩) atlas13 o271 (consOK (r:=⟨b14,p272⟩) atlas14 o272 (consOK (r:=⟨b15,p273⟩) atlas15 o273 (consOK (r:=⟨b16,p274⟩) atlas16 o274 (consOK (r:=⟨b17,p275⟩) atlas17 o275 nilOK))))) (by decide +kernel)
def row274_0 : List Row := [⟨b03,p272⟩,⟨b04,p273⟩,⟨b05,p274⟩,⟨b06,p275⟩,⟨b07,p276⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check274_0 : Done 3113510400 310 13 274 0 :=
  finish (rs:=row274_0) (by decide) (by decide) (consOK (r:=⟨b03,p272⟩) atlas03 o272 (consOK (r:=⟨b04,p273⟩) atlas04 o273 (consOK (r:=⟨b05,p274⟩) atlas05 o274 (consOK (r:=⟨b06,p275⟩) atlas06 o275 (consOK (r:=⟨b07,p276⟩) atlas07 o276 nilOK))))) (by decide +kernel)
def row274_1 : List Row := [⟨b13,p272⟩,⟨b14,p273⟩,⟨b15,p274⟩,⟨b16,p275⟩,⟨b17,p276⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check274_1 : Done 3113510400 310 13 274 1 :=
  finish (rs:=row274_1) (by decide) (by decide) (consOK (r:=⟨b13,p272⟩) atlas13 o272 (consOK (r:=⟨b14,p273⟩) atlas14 o273 (consOK (r:=⟨b15,p274⟩) atlas15 o274 (consOK (r:=⟨b16,p275⟩) atlas16 o275 (consOK (r:=⟨b17,p276⟩) atlas17 o276 nilOK))))) (by decide +kernel)
def row275_0 : List Row := [⟨b03,p273⟩,⟨b04,p274⟩,⟨b05,p275⟩,⟨b06,p276⟩,⟨b07,p277⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check275_0 : Done 3113510400 310 13 275 0 :=
  finish (rs:=row275_0) (by decide) (by decide) (consOK (r:=⟨b03,p273⟩) atlas03 o273 (consOK (r:=⟨b04,p274⟩) atlas04 o274 (consOK (r:=⟨b05,p275⟩) atlas05 o275 (consOK (r:=⟨b06,p276⟩) atlas06 o276 (consOK (r:=⟨b07,p277⟩) atlas07 o277 nilOK))))) (by decide +kernel)
def row275_1 : List Row := [⟨b13,p273⟩,⟨b14,p274⟩,⟨b15,p275⟩,⟨b16,p276⟩,⟨b17,p277⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check275_1 : Done 3113510400 310 13 275 1 :=
  finish (rs:=row275_1) (by decide) (by decide) (consOK (r:=⟨b13,p273⟩) atlas13 o273 (consOK (r:=⟨b14,p274⟩) atlas14 o274 (consOK (r:=⟨b15,p275⟩) atlas15 o275 (consOK (r:=⟨b16,p276⟩) atlas16 o276 (consOK (r:=⟨b17,p277⟩) atlas17 o277 nilOK))))) (by decide +kernel)
def row276_0 : List Row := [⟨b03,p274⟩,⟨b04,p275⟩,⟨b05,p276⟩,⟨b06,p277⟩,⟨b07,p278⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check276_0 : Done 3113510400 310 13 276 0 :=
  finish (rs:=row276_0) (by decide) (by decide) (consOK (r:=⟨b03,p274⟩) atlas03 o274 (consOK (r:=⟨b04,p275⟩) atlas04 o275 (consOK (r:=⟨b05,p276⟩) atlas05 o276 (consOK (r:=⟨b06,p277⟩) atlas06 o277 (consOK (r:=⟨b07,p278⟩) atlas07 o278 nilOK))))) (by decide +kernel)
def row276_1 : List Row := [⟨b13,p274⟩,⟨b14,p275⟩,⟨b15,p276⟩,⟨b16,p277⟩,⟨b17,p278⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check276_1 : Done 3113510400 310 13 276 1 :=
  finish (rs:=row276_1) (by decide) (by decide) (consOK (r:=⟨b13,p274⟩) atlas13 o274 (consOK (r:=⟨b14,p275⟩) atlas14 o275 (consOK (r:=⟨b15,p276⟩) atlas15 o276 (consOK (r:=⟨b16,p277⟩) atlas16 o277 (consOK (r:=⟨b17,p278⟩) atlas17 o278 nilOK))))) (by decide +kernel)
def row277_0 : List Row := [⟨b03,p275⟩,⟨b04,p276⟩,⟨b05,p277⟩,⟨b06,p278⟩,⟨b07,p279⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check277_0 : Done 3113510400 310 13 277 0 :=
  finish (rs:=row277_0) (by decide) (by decide) (consOK (r:=⟨b03,p275⟩) atlas03 o275 (consOK (r:=⟨b04,p276⟩) atlas04 o276 (consOK (r:=⟨b05,p277⟩) atlas05 o277 (consOK (r:=⟨b06,p278⟩) atlas06 o278 (consOK (r:=⟨b07,p279⟩) atlas07 o279 nilOK))))) (by decide +kernel)
def row277_1 : List Row := [⟨b13,p275⟩,⟨b14,p276⟩,⟨b15,p277⟩,⟨b16,p278⟩,⟨b17,p279⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check277_1 : Done 3113510400 310 13 277 1 :=
  finish (rs:=row277_1) (by decide) (by decide) (consOK (r:=⟨b13,p275⟩) atlas13 o275 (consOK (r:=⟨b14,p276⟩) atlas14 o276 (consOK (r:=⟨b15,p277⟩) atlas15 o277 (consOK (r:=⟨b16,p278⟩) atlas16 o278 (consOK (r:=⟨b17,p279⟩) atlas17 o279 nilOK))))) (by decide +kernel)
def row278_0 : List Row := [⟨b03,p276⟩,⟨b04,p277⟩,⟨b05,p278⟩,⟨b06,p279⟩,⟨b07,p280⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check278_0 : Done 3113510400 310 13 278 0 :=
  finish (rs:=row278_0) (by decide) (by decide) (consOK (r:=⟨b03,p276⟩) atlas03 o276 (consOK (r:=⟨b04,p277⟩) atlas04 o277 (consOK (r:=⟨b05,p278⟩) atlas05 o278 (consOK (r:=⟨b06,p279⟩) atlas06 o279 (consOK (r:=⟨b07,p280⟩) atlas07 o280 nilOK))))) (by decide +kernel)
def row278_1 : List Row := [⟨b13,p276⟩,⟨b14,p277⟩,⟨b15,p278⟩,⟨b16,p279⟩,⟨b17,p280⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check278_1 : Done 3113510400 310 13 278 1 :=
  finish (rs:=row278_1) (by decide) (by decide) (consOK (r:=⟨b13,p276⟩) atlas13 o276 (consOK (r:=⟨b14,p277⟩) atlas14 o277 (consOK (r:=⟨b15,p278⟩) atlas15 o278 (consOK (r:=⟨b16,p279⟩) atlas16 o279 (consOK (r:=⟨b17,p280⟩) atlas17 o280 nilOK))))) (by decide +kernel)
def row279_0 : List Row := [⟨b03,p277⟩,⟨b04,p278⟩,⟨b05,p279⟩,⟨b06,p280⟩,⟨b07,p281⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check279_0 : Done 3113510400 310 13 279 0 :=
  finish (rs:=row279_0) (by decide) (by decide) (consOK (r:=⟨b03,p277⟩) atlas03 o277 (consOK (r:=⟨b04,p278⟩) atlas04 o278 (consOK (r:=⟨b05,p279⟩) atlas05 o279 (consOK (r:=⟨b06,p280⟩) atlas06 o280 (consOK (r:=⟨b07,p281⟩) atlas07 o281 nilOK))))) (by decide +kernel)
def row279_1 : List Row := [⟨b13,p277⟩,⟨b14,p278⟩,⟨b15,p279⟩,⟨b16,p280⟩,⟨b17,p281⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check279_1 : Done 3113510400 310 13 279 1 :=
  finish (rs:=row279_1) (by decide) (by decide) (consOK (r:=⟨b13,p277⟩) atlas13 o277 (consOK (r:=⟨b14,p278⟩) atlas14 o278 (consOK (r:=⟨b15,p279⟩) atlas15 o279 (consOK (r:=⟨b16,p280⟩) atlas16 o280 (consOK (r:=⟨b17,p281⟩) atlas17 o281 nilOK))))) (by decide +kernel)
def row280_0 : List Row := [⟨b03,p278⟩,⟨b04,p279⟩,⟨b05,p280⟩,⟨b06,p281⟩,⟨b07,p282⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check280_0 : Done 3113510400 310 13 280 0 :=
  finish (rs:=row280_0) (by decide) (by decide) (consOK (r:=⟨b03,p278⟩) atlas03 o278 (consOK (r:=⟨b04,p279⟩) atlas04 o279 (consOK (r:=⟨b05,p280⟩) atlas05 o280 (consOK (r:=⟨b06,p281⟩) atlas06 o281 (consOK (r:=⟨b07,p282⟩) atlas07 o282 nilOK))))) (by decide +kernel)
def row280_1 : List Row := [⟨b13,p278⟩,⟨b14,p279⟩,⟨b15,p280⟩,⟨b16,p281⟩,⟨b17,p282⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check280_1 : Done 3113510400 310 13 280 1 :=
  finish (rs:=row280_1) (by decide) (by decide) (consOK (r:=⟨b13,p278⟩) atlas13 o278 (consOK (r:=⟨b14,p279⟩) atlas14 o279 (consOK (r:=⟨b15,p280⟩) atlas15 o280 (consOK (r:=⟨b16,p281⟩) atlas16 o281 (consOK (r:=⟨b17,p282⟩) atlas17 o282 nilOK))))) (by decide +kernel)
def row281_0 : List Row := [⟨b03,p279⟩,⟨b04,p280⟩,⟨b05,p281⟩,⟨b06,p282⟩,⟨b07,p283⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check281_0 : Done 3113510400 310 13 281 0 :=
  finish (rs:=row281_0) (by decide) (by decide) (consOK (r:=⟨b03,p279⟩) atlas03 o279 (consOK (r:=⟨b04,p280⟩) atlas04 o280 (consOK (r:=⟨b05,p281⟩) atlas05 o281 (consOK (r:=⟨b06,p282⟩) atlas06 o282 (consOK (r:=⟨b07,p283⟩) atlas07 o283 nilOK))))) (by decide +kernel)
def row281_1 : List Row := [⟨b13,p279⟩,⟨b14,p280⟩,⟨b15,p281⟩,⟨b16,p282⟩,⟨b17,p283⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check281_1 : Done 3113510400 310 13 281 1 :=
  finish (rs:=row281_1) (by decide) (by decide) (consOK (r:=⟨b13,p279⟩) atlas13 o279 (consOK (r:=⟨b14,p280⟩) atlas14 o280 (consOK (r:=⟨b15,p281⟩) atlas15 o281 (consOK (r:=⟨b16,p282⟩) atlas16 o282 (consOK (r:=⟨b17,p283⟩) atlas17 o283 nilOK))))) (by decide +kernel)
def row282_0 : List Row := [⟨b03,p280⟩,⟨b04,p281⟩,⟨b05,p282⟩,⟨b06,p283⟩,⟨b07,p284⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check282_0 : Done 3113510400 310 13 282 0 :=
  finish (rs:=row282_0) (by decide) (by decide) (consOK (r:=⟨b03,p280⟩) atlas03 o280 (consOK (r:=⟨b04,p281⟩) atlas04 o281 (consOK (r:=⟨b05,p282⟩) atlas05 o282 (consOK (r:=⟨b06,p283⟩) atlas06 o283 (consOK (r:=⟨b07,p284⟩) atlas07 o284 nilOK))))) (by decide +kernel)
def row282_1 : List Row := [⟨b13,p280⟩,⟨b14,p281⟩,⟨b15,p282⟩,⟨b16,p283⟩,⟨b17,p284⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check282_1 : Done 3113510400 310 13 282 1 :=
  finish (rs:=row282_1) (by decide) (by decide) (consOK (r:=⟨b13,p280⟩) atlas13 o280 (consOK (r:=⟨b14,p281⟩) atlas14 o281 (consOK (r:=⟨b15,p282⟩) atlas15 o282 (consOK (r:=⟨b16,p283⟩) atlas16 o283 (consOK (r:=⟨b17,p284⟩) atlas17 o284 nilOK))))) (by decide +kernel)
def row283_0 : List Row := [⟨b03,p281⟩,⟨b04,p282⟩,⟨b05,p283⟩,⟨b06,p284⟩,⟨b07,p285⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check283_0 : Done 3113510400 310 13 283 0 :=
  finish (rs:=row283_0) (by decide) (by decide) (consOK (r:=⟨b03,p281⟩) atlas03 o281 (consOK (r:=⟨b04,p282⟩) atlas04 o282 (consOK (r:=⟨b05,p283⟩) atlas05 o283 (consOK (r:=⟨b06,p284⟩) atlas06 o284 (consOK (r:=⟨b07,p285⟩) atlas07 o285 nilOK))))) (by decide +kernel)
def row283_1 : List Row := [⟨b13,p281⟩,⟨b14,p282⟩,⟨b15,p283⟩,⟨b16,p284⟩,⟨b17,p285⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check283_1 : Done 3113510400 310 13 283 1 :=
  finish (rs:=row283_1) (by decide) (by decide) (consOK (r:=⟨b13,p281⟩) atlas13 o281 (consOK (r:=⟨b14,p282⟩) atlas14 o282 (consOK (r:=⟨b15,p283⟩) atlas15 o283 (consOK (r:=⟨b16,p284⟩) atlas16 o284 (consOK (r:=⟨b17,p285⟩) atlas17 o285 nilOK))))) (by decide +kernel)
def row284_0 : List Row := [⟨b03,p282⟩,⟨b04,p283⟩,⟨b05,p284⟩,⟨b06,p285⟩,⟨b07,p286⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check284_0 : Done 3113510400 310 13 284 0 :=
  finish (rs:=row284_0) (by decide) (by decide) (consOK (r:=⟨b03,p282⟩) atlas03 o282 (consOK (r:=⟨b04,p283⟩) atlas04 o283 (consOK (r:=⟨b05,p284⟩) atlas05 o284 (consOK (r:=⟨b06,p285⟩) atlas06 o285 (consOK (r:=⟨b07,p286⟩) atlas07 o286 nilOK))))) (by decide +kernel)
def row284_1 : List Row := [⟨b13,p282⟩,⟨b14,p283⟩,⟨b15,p284⟩,⟨b16,p285⟩,⟨b17,p286⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check284_1 : Done 3113510400 310 13 284 1 :=
  finish (rs:=row284_1) (by decide) (by decide) (consOK (r:=⟨b13,p282⟩) atlas13 o282 (consOK (r:=⟨b14,p283⟩) atlas14 o283 (consOK (r:=⟨b15,p284⟩) atlas15 o284 (consOK (r:=⟨b16,p285⟩) atlas16 o285 (consOK (r:=⟨b17,p286⟩) atlas17 o286 nilOK))))) (by decide +kernel)
def row285_0 : List Row := [⟨b03,p283⟩,⟨b04,p284⟩,⟨b05,p285⟩,⟨b06,p286⟩,⟨b07,p287⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check285_0 : Done 3113510400 310 13 285 0 :=
  finish (rs:=row285_0) (by decide) (by decide) (consOK (r:=⟨b03,p283⟩) atlas03 o283 (consOK (r:=⟨b04,p284⟩) atlas04 o284 (consOK (r:=⟨b05,p285⟩) atlas05 o285 (consOK (r:=⟨b06,p286⟩) atlas06 o286 (consOK (r:=⟨b07,p287⟩) atlas07 o287 nilOK))))) (by decide +kernel)
def row285_1 : List Row := [⟨b13,p283⟩,⟨b14,p284⟩,⟨b15,p285⟩,⟨b16,p286⟩,⟨b17,p287⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check285_1 : Done 3113510400 310 13 285 1 :=
  finish (rs:=row285_1) (by decide) (by decide) (consOK (r:=⟨b13,p283⟩) atlas13 o283 (consOK (r:=⟨b14,p284⟩) atlas14 o284 (consOK (r:=⟨b15,p285⟩) atlas15 o285 (consOK (r:=⟨b16,p286⟩) atlas16 o286 (consOK (r:=⟨b17,p287⟩) atlas17 o287 nilOK))))) (by decide +kernel)
def row286_0 : List Row := [⟨b03,p284⟩,⟨b04,p285⟩,⟨b05,p286⟩,⟨b06,p287⟩,⟨b07,p288⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check286_0 : Done 3113510400 310 13 286 0 :=
  finish (rs:=row286_0) (by decide) (by decide) (consOK (r:=⟨b03,p284⟩) atlas03 o284 (consOK (r:=⟨b04,p285⟩) atlas04 o285 (consOK (r:=⟨b05,p286⟩) atlas05 o286 (consOK (r:=⟨b06,p287⟩) atlas06 o287 (consOK (r:=⟨b07,p288⟩) atlas07 o288 nilOK))))) (by decide +kernel)
def row286_1 : List Row := [⟨b13,p284⟩,⟨b14,p285⟩,⟨b15,p286⟩,⟨b16,p287⟩,⟨b17,p288⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check286_1 : Done 3113510400 310 13 286 1 :=
  finish (rs:=row286_1) (by decide) (by decide) (consOK (r:=⟨b13,p284⟩) atlas13 o284 (consOK (r:=⟨b14,p285⟩) atlas14 o285 (consOK (r:=⟨b15,p286⟩) atlas15 o286 (consOK (r:=⟨b16,p287⟩) atlas16 o287 (consOK (r:=⟨b17,p288⟩) atlas17 o288 nilOK))))) (by decide +kernel)
def row287_0 : List Row := [⟨b03,p285⟩,⟨b04,p286⟩,⟨b05,p287⟩,⟨b06,p288⟩,⟨b07,p289⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check287_0 : Done 3113510400 310 13 287 0 :=
  finish (rs:=row287_0) (by decide) (by decide) (consOK (r:=⟨b03,p285⟩) atlas03 o285 (consOK (r:=⟨b04,p286⟩) atlas04 o286 (consOK (r:=⟨b05,p287⟩) atlas05 o287 (consOK (r:=⟨b06,p288⟩) atlas06 o288 (consOK (r:=⟨b07,p289⟩) atlas07 o289 nilOK))))) (by decide +kernel)
def row287_1 : List Row := [⟨b13,p285⟩,⟨b14,p286⟩,⟨b15,p287⟩,⟨b16,p288⟩,⟨b17,p289⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check287_1 : Done 3113510400 310 13 287 1 :=
  finish (rs:=row287_1) (by decide) (by decide) (consOK (r:=⟨b13,p285⟩) atlas13 o285 (consOK (r:=⟨b14,p286⟩) atlas14 o286 (consOK (r:=⟨b15,p287⟩) atlas15 o287 (consOK (r:=⟨b16,p288⟩) atlas16 o288 (consOK (r:=⟨b17,p289⟩) atlas17 o289 nilOK))))) (by decide +kernel)
def row288_0 : List Row := [⟨b03,p286⟩,⟨b04,p287⟩,⟨b05,p288⟩,⟨b06,p289⟩,⟨b07,p290⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check288_0 : Done 3113510400 310 13 288 0 :=
  finish (rs:=row288_0) (by decide) (by decide) (consOK (r:=⟨b03,p286⟩) atlas03 o286 (consOK (r:=⟨b04,p287⟩) atlas04 o287 (consOK (r:=⟨b05,p288⟩) atlas05 o288 (consOK (r:=⟨b06,p289⟩) atlas06 o289 (consOK (r:=⟨b07,p290⟩) atlas07 o290 nilOK))))) (by decide +kernel)
def row288_1 : List Row := [⟨b13,p286⟩,⟨b14,p287⟩,⟨b15,p288⟩,⟨b16,p289⟩,⟨b17,p290⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check288_1 : Done 3113510400 310 13 288 1 :=
  finish (rs:=row288_1) (by decide) (by decide) (consOK (r:=⟨b13,p286⟩) atlas13 o286 (consOK (r:=⟨b14,p287⟩) atlas14 o287 (consOK (r:=⟨b15,p288⟩) atlas15 o288 (consOK (r:=⟨b16,p289⟩) atlas16 o289 (consOK (r:=⟨b17,p290⟩) atlas17 o290 nilOK))))) (by decide +kernel)
def row289_0 : List Row := [⟨b03,p287⟩,⟨b04,p288⟩,⟨b05,p289⟩,⟨b06,p290⟩,⟨b07,p291⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check289_0 : Done 3113510400 310 13 289 0 :=
  finish (rs:=row289_0) (by decide) (by decide) (consOK (r:=⟨b03,p287⟩) atlas03 o287 (consOK (r:=⟨b04,p288⟩) atlas04 o288 (consOK (r:=⟨b05,p289⟩) atlas05 o289 (consOK (r:=⟨b06,p290⟩) atlas06 o290 (consOK (r:=⟨b07,p291⟩) atlas07 o291 nilOK))))) (by decide +kernel)
def row289_1 : List Row := [⟨b13,p287⟩,⟨b14,p288⟩,⟨b15,p289⟩,⟨b16,p290⟩,⟨b17,p291⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check289_1 : Done 3113510400 310 13 289 1 :=
  finish (rs:=row289_1) (by decide) (by decide) (consOK (r:=⟨b13,p287⟩) atlas13 o287 (consOK (r:=⟨b14,p288⟩) atlas14 o288 (consOK (r:=⟨b15,p289⟩) atlas15 o289 (consOK (r:=⟨b16,p290⟩) atlas16 o290 (consOK (r:=⟨b17,p291⟩) atlas17 o291 nilOK))))) (by decide +kernel)
def row290_0 : List Row := [⟨b03,p288⟩,⟨b04,p289⟩,⟨b05,p290⟩,⟨b06,p291⟩,⟨b07,p292⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check290_0 : Done 3113510400 310 13 290 0 :=
  finish (rs:=row290_0) (by decide) (by decide) (consOK (r:=⟨b03,p288⟩) atlas03 o288 (consOK (r:=⟨b04,p289⟩) atlas04 o289 (consOK (r:=⟨b05,p290⟩) atlas05 o290 (consOK (r:=⟨b06,p291⟩) atlas06 o291 (consOK (r:=⟨b07,p292⟩) atlas07 o292 nilOK))))) (by decide +kernel)
def row290_1 : List Row := [⟨b13,p288⟩,⟨b14,p289⟩,⟨b15,p290⟩,⟨b16,p291⟩,⟨b17,p292⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check290_1 : Done 3113510400 310 13 290 1 :=
  finish (rs:=row290_1) (by decide) (by decide) (consOK (r:=⟨b13,p288⟩) atlas13 o288 (consOK (r:=⟨b14,p289⟩) atlas14 o289 (consOK (r:=⟨b15,p290⟩) atlas15 o290 (consOK (r:=⟨b16,p291⟩) atlas16 o291 (consOK (r:=⟨b17,p292⟩) atlas17 o292 nilOK))))) (by decide +kernel)
def row291_0 : List Row := [⟨b03,p289⟩,⟨b04,p290⟩,⟨b05,p291⟩,⟨b06,p292⟩,⟨b07,p293⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check291_0 : Done 3113510400 310 13 291 0 :=
  finish (rs:=row291_0) (by decide) (by decide) (consOK (r:=⟨b03,p289⟩) atlas03 o289 (consOK (r:=⟨b04,p290⟩) atlas04 o290 (consOK (r:=⟨b05,p291⟩) atlas05 o291 (consOK (r:=⟨b06,p292⟩) atlas06 o292 (consOK (r:=⟨b07,p293⟩) atlas07 o293 nilOK))))) (by decide +kernel)
def row291_1 : List Row := [⟨b13,p289⟩,⟨b14,p290⟩,⟨b15,p291⟩,⟨b16,p292⟩,⟨b17,p293⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check291_1 : Done 3113510400 310 13 291 1 :=
  finish (rs:=row291_1) (by decide) (by decide) (consOK (r:=⟨b13,p289⟩) atlas13 o289 (consOK (r:=⟨b14,p290⟩) atlas14 o290 (consOK (r:=⟨b15,p291⟩) atlas15 o291 (consOK (r:=⟨b16,p292⟩) atlas16 o292 (consOK (r:=⟨b17,p293⟩) atlas17 o293 nilOK))))) (by decide +kernel)
def row292_0 : List Row := [⟨b03,p290⟩,⟨b04,p291⟩,⟨b05,p292⟩,⟨b06,p293⟩,⟨b07,p294⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check292_0 : Done 3113510400 310 13 292 0 :=
  finish (rs:=row292_0) (by decide) (by decide) (consOK (r:=⟨b03,p290⟩) atlas03 o290 (consOK (r:=⟨b04,p291⟩) atlas04 o291 (consOK (r:=⟨b05,p292⟩) atlas05 o292 (consOK (r:=⟨b06,p293⟩) atlas06 o293 (consOK (r:=⟨b07,p294⟩) atlas07 o294 nilOK))))) (by decide +kernel)
def row292_1 : List Row := [⟨b13,p290⟩,⟨b14,p291⟩,⟨b15,p292⟩,⟨b16,p293⟩,⟨b17,p294⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check292_1 : Done 3113510400 310 13 292 1 :=
  finish (rs:=row292_1) (by decide) (by decide) (consOK (r:=⟨b13,p290⟩) atlas13 o290 (consOK (r:=⟨b14,p291⟩) atlas14 o291 (consOK (r:=⟨b15,p292⟩) atlas15 o292 (consOK (r:=⟨b16,p293⟩) atlas16 o293 (consOK (r:=⟨b17,p294⟩) atlas17 o294 nilOK))))) (by decide +kernel)
def row293_0 : List Row := [⟨b03,p291⟩,⟨b04,p292⟩,⟨b05,p293⟩,⟨b06,p294⟩,⟨b07,p295⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check293_0 : Done 3113510400 310 13 293 0 :=
  finish (rs:=row293_0) (by decide) (by decide) (consOK (r:=⟨b03,p291⟩) atlas03 o291 (consOK (r:=⟨b04,p292⟩) atlas04 o292 (consOK (r:=⟨b05,p293⟩) atlas05 o293 (consOK (r:=⟨b06,p294⟩) atlas06 o294 (consOK (r:=⟨b07,p295⟩) atlas07 o295 nilOK))))) (by decide +kernel)
def row293_1 : List Row := [⟨b13,p291⟩,⟨b14,p292⟩,⟨b15,p293⟩,⟨b16,p294⟩,⟨b17,p295⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check293_1 : Done 3113510400 310 13 293 1 :=
  finish (rs:=row293_1) (by decide) (by decide) (consOK (r:=⟨b13,p291⟩) atlas13 o291 (consOK (r:=⟨b14,p292⟩) atlas14 o292 (consOK (r:=⟨b15,p293⟩) atlas15 o293 (consOK (r:=⟨b16,p294⟩) atlas16 o294 (consOK (r:=⟨b17,p295⟩) atlas17 o295 nilOK))))) (by decide +kernel)
def row294_0 : List Row := [⟨b03,p292⟩,⟨b04,p293⟩,⟨b05,p294⟩,⟨b06,p295⟩,⟨b07,p296⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check294_0 : Done 3113510400 310 13 294 0 :=
  finish (rs:=row294_0) (by decide) (by decide) (consOK (r:=⟨b03,p292⟩) atlas03 o292 (consOK (r:=⟨b04,p293⟩) atlas04 o293 (consOK (r:=⟨b05,p294⟩) atlas05 o294 (consOK (r:=⟨b06,p295⟩) atlas06 o295 (consOK (r:=⟨b07,p296⟩) atlas07 o296 nilOK))))) (by decide +kernel)
def row294_1 : List Row := [⟨b13,p292⟩,⟨b14,p293⟩,⟨b15,p294⟩,⟨b16,p295⟩,⟨b17,p296⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check294_1 : Done 3113510400 310 13 294 1 :=
  finish (rs:=row294_1) (by decide) (by decide) (consOK (r:=⟨b13,p292⟩) atlas13 o292 (consOK (r:=⟨b14,p293⟩) atlas14 o293 (consOK (r:=⟨b15,p294⟩) atlas15 o294 (consOK (r:=⟨b16,p295⟩) atlas16 o295 (consOK (r:=⟨b17,p296⟩) atlas17 o296 nilOK))))) (by decide +kernel)
def row295_0 : List Row := [⟨b03,p293⟩,⟨b04,p294⟩,⟨b05,p295⟩,⟨b06,p296⟩,⟨b07,p297⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check295_0 : Done 3113510400 310 13 295 0 :=
  finish (rs:=row295_0) (by decide) (by decide) (consOK (r:=⟨b03,p293⟩) atlas03 o293 (consOK (r:=⟨b04,p294⟩) atlas04 o294 (consOK (r:=⟨b05,p295⟩) atlas05 o295 (consOK (r:=⟨b06,p296⟩) atlas06 o296 (consOK (r:=⟨b07,p297⟩) atlas07 o297 nilOK))))) (by decide +kernel)
def row295_1 : List Row := [⟨b13,p293⟩,⟨b14,p294⟩,⟨b15,p295⟩,⟨b16,p296⟩,⟨b17,p297⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check295_1 : Done 3113510400 310 13 295 1 :=
  finish (rs:=row295_1) (by decide) (by decide) (consOK (r:=⟨b13,p293⟩) atlas13 o293 (consOK (r:=⟨b14,p294⟩) atlas14 o294 (consOK (r:=⟨b15,p295⟩) atlas15 o295 (consOK (r:=⟨b16,p296⟩) atlas16 o296 (consOK (r:=⟨b17,p297⟩) atlas17 o297 nilOK))))) (by decide +kernel)
def row296_0 : List Row := [⟨b03,p294⟩,⟨b04,p295⟩,⟨b05,p296⟩,⟨b06,p297⟩,⟨b07,p298⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check296_0 : Done 3113510400 310 13 296 0 :=
  finish (rs:=row296_0) (by decide) (by decide) (consOK (r:=⟨b03,p294⟩) atlas03 o294 (consOK (r:=⟨b04,p295⟩) atlas04 o295 (consOK (r:=⟨b05,p296⟩) atlas05 o296 (consOK (r:=⟨b06,p297⟩) atlas06 o297 (consOK (r:=⟨b07,p298⟩) atlas07 o298 nilOK))))) (by decide +kernel)
def row296_1 : List Row := [⟨b13,p294⟩,⟨b14,p295⟩,⟨b15,p296⟩,⟨b16,p297⟩,⟨b17,p298⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check296_1 : Done 3113510400 310 13 296 1 :=
  finish (rs:=row296_1) (by decide) (by decide) (consOK (r:=⟨b13,p294⟩) atlas13 o294 (consOK (r:=⟨b14,p295⟩) atlas14 o295 (consOK (r:=⟨b15,p296⟩) atlas15 o296 (consOK (r:=⟨b16,p297⟩) atlas16 o297 (consOK (r:=⟨b17,p298⟩) atlas17 o298 nilOK))))) (by decide +kernel)
def row297_0 : List Row := [⟨b03,p295⟩,⟨b04,p296⟩,⟨b05,p297⟩,⟨b06,p298⟩,⟨b07,p299⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check297_0 : Done 3113510400 310 13 297 0 :=
  finish (rs:=row297_0) (by decide) (by decide) (consOK (r:=⟨b03,p295⟩) atlas03 o295 (consOK (r:=⟨b04,p296⟩) atlas04 o296 (consOK (r:=⟨b05,p297⟩) atlas05 o297 (consOK (r:=⟨b06,p298⟩) atlas06 o298 (consOK (r:=⟨b07,p299⟩) atlas07 o299 nilOK))))) (by decide +kernel)
def row297_1 : List Row := [⟨b13,p295⟩,⟨b14,p296⟩,⟨b15,p297⟩,⟨b16,p298⟩,⟨b17,p299⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check297_1 : Done 3113510400 310 13 297 1 :=
  finish (rs:=row297_1) (by decide) (by decide) (consOK (r:=⟨b13,p295⟩) atlas13 o295 (consOK (r:=⟨b14,p296⟩) atlas14 o296 (consOK (r:=⟨b15,p297⟩) atlas15 o297 (consOK (r:=⟨b16,p298⟩) atlas16 o298 (consOK (r:=⟨b17,p299⟩) atlas17 o299 nilOK))))) (by decide +kernel)
def row298_0 : List Row := [⟨b03,p296⟩,⟨b04,p297⟩,⟨b05,p298⟩,⟨b06,p299⟩,⟨b07,p300⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check298_0 : Done 3113510400 310 13 298 0 :=
  finish (rs:=row298_0) (by decide) (by decide) (consOK (r:=⟨b03,p296⟩) atlas03 o296 (consOK (r:=⟨b04,p297⟩) atlas04 o297 (consOK (r:=⟨b05,p298⟩) atlas05 o298 (consOK (r:=⟨b06,p299⟩) atlas06 o299 (consOK (r:=⟨b07,p300⟩) atlas07 o300 nilOK))))) (by decide +kernel)
def row298_1 : List Row := [⟨b13,p296⟩,⟨b14,p297⟩,⟨b15,p298⟩,⟨b16,p299⟩,⟨b17,p300⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check298_1 : Done 3113510400 310 13 298 1 :=
  finish (rs:=row298_1) (by decide) (by decide) (consOK (r:=⟨b13,p296⟩) atlas13 o296 (consOK (r:=⟨b14,p297⟩) atlas14 o297 (consOK (r:=⟨b15,p298⟩) atlas15 o298 (consOK (r:=⟨b16,p299⟩) atlas16 o299 (consOK (r:=⟨b17,p300⟩) atlas17 o300 nilOK))))) (by decide +kernel)
def row299_0 : List Row := [⟨b03,p297⟩,⟨b04,p298⟩,⟨b05,p299⟩,⟨b06,p300⟩,⟨b07,p301⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check299_0 : Done 3113510400 310 13 299 0 :=
  finish (rs:=row299_0) (by decide) (by decide) (consOK (r:=⟨b03,p297⟩) atlas03 o297 (consOK (r:=⟨b04,p298⟩) atlas04 o298 (consOK (r:=⟨b05,p299⟩) atlas05 o299 (consOK (r:=⟨b06,p300⟩) atlas06 o300 (consOK (r:=⟨b07,p301⟩) atlas07 o301 nilOK))))) (by decide +kernel)
def row299_1 : List Row := [⟨b13,p297⟩,⟨b14,p298⟩,⟨b15,p299⟩,⟨b16,p300⟩,⟨b17,p301⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check299_1 : Done 3113510400 310 13 299 1 :=
  finish (rs:=row299_1) (by decide) (by decide) (consOK (r:=⟨b13,p297⟩) atlas13 o297 (consOK (r:=⟨b14,p298⟩) atlas14 o298 (consOK (r:=⟨b15,p299⟩) atlas15 o299 (consOK (r:=⟨b16,p300⟩) atlas16 o300 (consOK (r:=⟨b17,p301⟩) atlas17 o301 nilOK))))) (by decide +kernel)
def row300_0 : List Row := [⟨b03,p298⟩,⟨b04,p299⟩,⟨b05,p300⟩,⟨b06,p301⟩,⟨b07,p302⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check300_0 : Done 3113510400 310 13 300 0 :=
  finish (rs:=row300_0) (by decide) (by decide) (consOK (r:=⟨b03,p298⟩) atlas03 o298 (consOK (r:=⟨b04,p299⟩) atlas04 o299 (consOK (r:=⟨b05,p300⟩) atlas05 o300 (consOK (r:=⟨b06,p301⟩) atlas06 o301 (consOK (r:=⟨b07,p302⟩) atlas07 o302 nilOK))))) (by decide +kernel)
def row300_1 : List Row := [⟨b13,p298⟩,⟨b14,p299⟩,⟨b15,p300⟩,⟨b16,p301⟩,⟨b17,p302⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check300_1 : Done 3113510400 310 13 300 1 :=
  finish (rs:=row300_1) (by decide) (by decide) (consOK (r:=⟨b13,p298⟩) atlas13 o298 (consOK (r:=⟨b14,p299⟩) atlas14 o299 (consOK (r:=⟨b15,p300⟩) atlas15 o300 (consOK (r:=⟨b16,p301⟩) atlas16 o301 (consOK (r:=⟨b17,p302⟩) atlas17 o302 nilOK))))) (by decide +kernel)
def row301_0 : List Row := [⟨b03,p299⟩,⟨b04,p300⟩,⟨b05,p301⟩,⟨b06,p302⟩,⟨b07,p303⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check301_0 : Done 3113510400 310 13 301 0 :=
  finish (rs:=row301_0) (by decide) (by decide) (consOK (r:=⟨b03,p299⟩) atlas03 o299 (consOK (r:=⟨b04,p300⟩) atlas04 o300 (consOK (r:=⟨b05,p301⟩) atlas05 o301 (consOK (r:=⟨b06,p302⟩) atlas06 o302 (consOK (r:=⟨b07,p303⟩) atlas07 o303 nilOK))))) (by decide +kernel)
def row301_1 : List Row := [⟨b13,p299⟩,⟨b14,p300⟩,⟨b15,p301⟩,⟨b16,p302⟩,⟨b17,p303⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check301_1 : Done 3113510400 310 13 301 1 :=
  finish (rs:=row301_1) (by decide) (by decide) (consOK (r:=⟨b13,p299⟩) atlas13 o299 (consOK (r:=⟨b14,p300⟩) atlas14 o300 (consOK (r:=⟨b15,p301⟩) atlas15 o301 (consOK (r:=⟨b16,p302⟩) atlas16 o302 (consOK (r:=⟨b17,p303⟩) atlas17 o303 nilOK))))) (by decide +kernel)
def row302_0 : List Row := [⟨b03,p300⟩,⟨b04,p301⟩,⟨b05,p302⟩,⟨b06,p303⟩,⟨b07,p304⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check302_0 : Done 3113510400 310 13 302 0 :=
  finish (rs:=row302_0) (by decide) (by decide) (consOK (r:=⟨b03,p300⟩) atlas03 o300 (consOK (r:=⟨b04,p301⟩) atlas04 o301 (consOK (r:=⟨b05,p302⟩) atlas05 o302 (consOK (r:=⟨b06,p303⟩) atlas06 o303 (consOK (r:=⟨b07,p304⟩) atlas07 o304 nilOK))))) (by decide +kernel)
def row302_1 : List Row := [⟨b13,p300⟩,⟨b14,p301⟩,⟨b15,p302⟩,⟨b16,p303⟩,⟨b17,p304⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check302_1 : Done 3113510400 310 13 302 1 :=
  finish (rs:=row302_1) (by decide) (by decide) (consOK (r:=⟨b13,p300⟩) atlas13 o300 (consOK (r:=⟨b14,p301⟩) atlas14 o301 (consOK (r:=⟨b15,p302⟩) atlas15 o302 (consOK (r:=⟨b16,p303⟩) atlas16 o303 (consOK (r:=⟨b17,p304⟩) atlas17 o304 nilOK))))) (by decide +kernel)
def row303_0 : List Row := [⟨b03,p301⟩,⟨b04,p302⟩,⟨b05,p303⟩,⟨b06,p304⟩,⟨b07,p305⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check303_0 : Done 3113510400 310 13 303 0 :=
  finish (rs:=row303_0) (by decide) (by decide) (consOK (r:=⟨b03,p301⟩) atlas03 o301 (consOK (r:=⟨b04,p302⟩) atlas04 o302 (consOK (r:=⟨b05,p303⟩) atlas05 o303 (consOK (r:=⟨b06,p304⟩) atlas06 o304 (consOK (r:=⟨b07,p305⟩) atlas07 o305 nilOK))))) (by decide +kernel)
def row303_1 : List Row := [⟨b13,p301⟩,⟨b14,p302⟩,⟨b15,p303⟩,⟨b16,p304⟩,⟨b17,p305⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check303_1 : Done 3113510400 310 13 303 1 :=
  finish (rs:=row303_1) (by decide) (by decide) (consOK (r:=⟨b13,p301⟩) atlas13 o301 (consOK (r:=⟨b14,p302⟩) atlas14 o302 (consOK (r:=⟨b15,p303⟩) atlas15 o303 (consOK (r:=⟨b16,p304⟩) atlas16 o304 (consOK (r:=⟨b17,p305⟩) atlas17 o305 nilOK))))) (by decide +kernel)
def row304_0 : List Row := [⟨b03,p302⟩,⟨b04,p303⟩,⟨b05,p304⟩,⟨b06,p305⟩,⟨b07,p306⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check304_0 : Done 3113510400 310 13 304 0 :=
  finish (rs:=row304_0) (by decide) (by decide) (consOK (r:=⟨b03,p302⟩) atlas03 o302 (consOK (r:=⟨b04,p303⟩) atlas04 o303 (consOK (r:=⟨b05,p304⟩) atlas05 o304 (consOK (r:=⟨b06,p305⟩) atlas06 o305 (consOK (r:=⟨b07,p306⟩) atlas07 o306 nilOK))))) (by decide +kernel)
def row304_1 : List Row := [⟨b13,p302⟩,⟨b14,p303⟩,⟨b15,p304⟩,⟨b16,p305⟩,⟨b17,p306⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check304_1 : Done 3113510400 310 13 304 1 :=
  finish (rs:=row304_1) (by decide) (by decide) (consOK (r:=⟨b13,p302⟩) atlas13 o302 (consOK (r:=⟨b14,p303⟩) atlas14 o303 (consOK (r:=⟨b15,p304⟩) atlas15 o304 (consOK (r:=⟨b16,p305⟩) atlas16 o305 (consOK (r:=⟨b17,p306⟩) atlas17 o306 nilOK))))) (by decide +kernel)
def row305_0 : List Row := [⟨b03,p303⟩,⟨b04,p304⟩,⟨b05,p305⟩,⟨b06,p306⟩,⟨b07,p307⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check305_0 : Done 3113510400 310 13 305 0 :=
  finish (rs:=row305_0) (by decide) (by decide) (consOK (r:=⟨b03,p303⟩) atlas03 o303 (consOK (r:=⟨b04,p304⟩) atlas04 o304 (consOK (r:=⟨b05,p305⟩) atlas05 o305 (consOK (r:=⟨b06,p306⟩) atlas06 o306 (consOK (r:=⟨b07,p307⟩) atlas07 o307 nilOK))))) (by decide +kernel)
def row305_1 : List Row := [⟨b13,p303⟩,⟨b14,p304⟩,⟨b15,p305⟩,⟨b16,p306⟩,⟨b17,p307⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check305_1 : Done 3113510400 310 13 305 1 :=
  finish (rs:=row305_1) (by decide) (by decide) (consOK (r:=⟨b13,p303⟩) atlas13 o303 (consOK (r:=⟨b14,p304⟩) atlas14 o304 (consOK (r:=⟨b15,p305⟩) atlas15 o305 (consOK (r:=⟨b16,p306⟩) atlas16 o306 (consOK (r:=⟨b17,p307⟩) atlas17 o307 nilOK))))) (by decide +kernel)
def row306_0 : List Row := [⟨b03,p304⟩,⟨b04,p305⟩,⟨b05,p306⟩,⟨b06,p307⟩,⟨b07,p308⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check306_0 : Done 3113510400 310 13 306 0 :=
  finish (rs:=row306_0) (by decide) (by decide) (consOK (r:=⟨b03,p304⟩) atlas03 o304 (consOK (r:=⟨b04,p305⟩) atlas04 o305 (consOK (r:=⟨b05,p306⟩) atlas05 o306 (consOK (r:=⟨b06,p307⟩) atlas06 o307 (consOK (r:=⟨b07,p308⟩) atlas07 o308 nilOK))))) (by decide +kernel)
def row306_1 : List Row := [⟨b13,p304⟩,⟨b14,p305⟩,⟨b15,p306⟩,⟨b16,p307⟩,⟨b17,p308⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check306_1 : Done 3113510400 310 13 306 1 :=
  finish (rs:=row306_1) (by decide) (by decide) (consOK (r:=⟨b13,p304⟩) atlas13 o304 (consOK (r:=⟨b14,p305⟩) atlas14 o305 (consOK (r:=⟨b15,p306⟩) atlas15 o306 (consOK (r:=⟨b16,p307⟩) atlas16 o307 (consOK (r:=⟨b17,p308⟩) atlas17 o308 nilOK))))) (by decide +kernel)
def row307_0 : List Row := [⟨b03,p305⟩,⟨b04,p306⟩,⟨b05,p307⟩,⟨b06,p308⟩,⟨b07,p309⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check307_0 : Done 3113510400 310 13 307 0 :=
  finish (rs:=row307_0) (by decide) (by decide) (consOK (r:=⟨b03,p305⟩) atlas03 o305 (consOK (r:=⟨b04,p306⟩) atlas04 o306 (consOK (r:=⟨b05,p307⟩) atlas05 o307 (consOK (r:=⟨b06,p308⟩) atlas06 o308 (consOK (r:=⟨b07,p309⟩) atlas07 o309 nilOK))))) (by decide +kernel)
def row307_1 : List Row := [⟨b13,p305⟩,⟨b14,p306⟩,⟨b15,p307⟩,⟨b16,p308⟩,⟨b17,p309⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check307_1 : Done 3113510400 310 13 307 1 :=
  finish (rs:=row307_1) (by decide) (by decide) (consOK (r:=⟨b13,p305⟩) atlas13 o305 (consOK (r:=⟨b14,p306⟩) atlas14 o306 (consOK (r:=⟨b15,p307⟩) atlas15 o307 (consOK (r:=⟨b16,p308⟩) atlas16 o308 (consOK (r:=⟨b17,p309⟩) atlas17 o309 nilOK))))) (by decide +kernel)
def row308_0 : List Row := [⟨b03,p306⟩,⟨b04,p307⟩,⟨b05,p308⟩,⟨b06,p309⟩,⟨b07,p310⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check308_0 : Done 3113510400 310 13 308 0 :=
  finish (rs:=row308_0) (by decide) (by decide) (consOK (r:=⟨b03,p306⟩) atlas03 o306 (consOK (r:=⟨b04,p307⟩) atlas04 o307 (consOK (r:=⟨b05,p308⟩) atlas05 o308 (consOK (r:=⟨b06,p309⟩) atlas06 o309 (consOK (r:=⟨b07,p310⟩) atlas07 o310 nilOK))))) (by decide +kernel)
def row308_1 : List Row := [⟨b13,p306⟩,⟨b14,p307⟩,⟨b15,p308⟩,⟨b16,p309⟩,⟨b17,p310⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check308_1 : Done 3113510400 310 13 308 1 :=
  finish (rs:=row308_1) (by decide) (by decide) (consOK (r:=⟨b13,p306⟩) atlas13 o306 (consOK (r:=⟨b14,p307⟩) atlas14 o307 (consOK (r:=⟨b15,p308⟩) atlas15 o308 (consOK (r:=⟨b16,p309⟩) atlas16 o309 (consOK (r:=⟨b17,p310⟩) atlas17 o310 nilOK))))) (by decide +kernel)
def row309_0 : List Row := [⟨b03,p307⟩,⟨b04,p308⟩,⟨b05,p309⟩,⟨b06,p310⟩,⟨b07,p311⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check309_0 : Done 3113510400 310 13 309 0 :=
  finish (rs:=row309_0) (by decide) (by decide) (consOK (r:=⟨b03,p307⟩) atlas03 o307 (consOK (r:=⟨b04,p308⟩) atlas04 o308 (consOK (r:=⟨b05,p309⟩) atlas05 o309 (consOK (r:=⟨b06,p310⟩) atlas06 o310 (consOK (r:=⟨b07,p311⟩) atlas07 o311 nilOK))))) (by decide +kernel)
def row309_1 : List Row := [⟨b13,p307⟩,⟨b14,p308⟩,⟨b15,p309⟩,⟨b16,p310⟩,⟨b17,p311⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check309_1 : Done 3113510400 310 13 309 1 :=
  finish (rs:=row309_1) (by decide) (by decide) (consOK (r:=⟨b13,p307⟩) atlas13 o307 (consOK (r:=⟨b14,p308⟩) atlas14 o308 (consOK (r:=⟨b15,p309⟩) atlas15 o309 (consOK (r:=⟨b16,p310⟩) atlas16 o310 (consOK (r:=⟨b17,p311⟩) atlas17 o311 nilOK))))) (by decide +kernel)
def row310_0 : List Row := [⟨b03,p308⟩,⟨b04,p309⟩,⟨b05,p310⟩,⟨b06,p311⟩,⟨b07,p312⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check310_0 : Done 3113510400 310 13 310 0 :=
  finish (rs:=row310_0) (by decide) (by decide) (consOK (r:=⟨b03,p308⟩) atlas03 o308 (consOK (r:=⟨b04,p309⟩) atlas04 o309 (consOK (r:=⟨b05,p310⟩) atlas05 o310 (consOK (r:=⟨b06,p311⟩) atlas06 o311 (consOK (r:=⟨b07,p312⟩) atlas07 o312 nilOK))))) (by decide +kernel)
def row310_1 : List Row := [⟨b13,p308⟩,⟨b14,p309⟩,⟨b15,p310⟩,⟨b16,p311⟩,⟨b17,p312⟩]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem check310_1 : Done 3113510400 310 13 310 1 :=
  finish (rs:=row310_1) (by decide) (by decide) (consOK (r:=⟨b13,p308⟩) atlas13 o308 (consOK (r:=⟨b14,p309⟩) atlas14 o309 (consOK (r:=⟨b15,p310⟩) atlas15 o310 (consOK (r:=⟨b16,p311⟩) atlas16 o311 (consOK (r:=⟨b17,p312⟩) atlas17 o312 nilOK))))) (by decide +kernel)
theorem run310 : Run 3113510400 310 13 310 := join check310_0 check310_1 closeRun
theorem run309 : Run 3113510400 310 13 309 := join check309_0 check309_1 run310
theorem run308 : Run 3113510400 310 13 308 := join check308_0 check308_1 run309
theorem run307 : Run 3113510400 310 13 307 := join check307_0 check307_1 run308
theorem run306 : Run 3113510400 310 13 306 := join check306_0 check306_1 run307
theorem run305 : Run 3113510400 310 13 305 := join check305_0 check305_1 run306
theorem run304 : Run 3113510400 310 13 304 := join check304_0 check304_1 run305
theorem run303 : Run 3113510400 310 13 303 := join check303_0 check303_1 run304
theorem run302 : Run 3113510400 310 13 302 := join check302_0 check302_1 run303
theorem run301 : Run 3113510400 310 13 301 := join check301_0 check301_1 run302
theorem run300 : Run 3113510400 310 13 300 := join check300_0 check300_1 run301
theorem run299 : Run 3113510400 310 13 299 := join check299_0 check299_1 run300
theorem run298 : Run 3113510400 310 13 298 := join check298_0 check298_1 run299
theorem run297 : Run 3113510400 310 13 297 := join check297_0 check297_1 run298
theorem run296 : Run 3113510400 310 13 296 := join check296_0 check296_1 run297
theorem run295 : Run 3113510400 310 13 295 := join check295_0 check295_1 run296
theorem run294 : Run 3113510400 310 13 294 := join check294_0 check294_1 run295
theorem run293 : Run 3113510400 310 13 293 := join check293_0 check293_1 run294
theorem run292 : Run 3113510400 310 13 292 := join check292_0 check292_1 run293
theorem run291 : Run 3113510400 310 13 291 := join check291_0 check291_1 run292
theorem run290 : Run 3113510400 310 13 290 := join check290_0 check290_1 run291
theorem run289 : Run 3113510400 310 13 289 := join check289_0 check289_1 run290
theorem run288 : Run 3113510400 310 13 288 := join check288_0 check288_1 run289
theorem run287 : Run 3113510400 310 13 287 := join check287_0 check287_1 run288
theorem run286 : Run 3113510400 310 13 286 := join check286_0 check286_1 run287
theorem run285 : Run 3113510400 310 13 285 := join check285_0 check285_1 run286
theorem run284 : Run 3113510400 310 13 284 := join check284_0 check284_1 run285
theorem run283 : Run 3113510400 310 13 283 := join check283_0 check283_1 run284
theorem run282 : Run 3113510400 310 13 282 := join check282_0 check282_1 run283
theorem run281 : Run 3113510400 310 13 281 := join check281_0 check281_1 run282
theorem run280 : Run 3113510400 310 13 280 := join check280_0 check280_1 run281
theorem run279 : Run 3113510400 310 13 279 := join check279_0 check279_1 run280
theorem run278 : Run 3113510400 310 13 278 := join check278_0 check278_1 run279
theorem run277 : Run 3113510400 310 13 277 := join check277_0 check277_1 run278
theorem run276 : Run 3113510400 310 13 276 := join check276_0 check276_1 run277
theorem run275 : Run 3113510400 310 13 275 := join check275_0 check275_1 run276
theorem run274 : Run 3113510400 310 13 274 := join check274_0 check274_1 run275
theorem run273 : Run 3113510400 310 13 273 := join check273_0 check273_1 run274
theorem run272 : Run 3113510400 310 13 272 := join check272_0 check272_1 run273
theorem run271 : Run 3113510400 310 13 271 := join check271_0 check271_1 run272
theorem run270 : Run 3113510400 310 13 270 := join check270_0 check270_1 run271
theorem run269 : Run 3113510400 310 13 269 := join check269_0 check269_1 run270
theorem run268 : Run 3113510400 310 13 268 := join check268_0 check268_1 run269
theorem run267 : Run 3113510400 310 13 267 := join check267_0 check267_1 run268
theorem run266 : Run 3113510400 310 13 266 := join check266_0 check266_1 run267
theorem run265 : Run 3113510400 310 13 265 := join check265_0 check265_1 run266
theorem run264 : Run 3113510400 310 13 264 := join check264_0 check264_1 run265
theorem run263 : Run 3113510400 310 13 263 := join check263_0 check263_1 run264
theorem run262 : Run 3113510400 310 13 262 := join check262_0 check262_1 run263
theorem run261 : Run 3113510400 310 13 261 := join check261_0 check261_1 run262
theorem run260 : Run 3113510400 310 13 260 := join check260_0 check260_1 run261
theorem run259 : Run 3113510400 310 13 259 := join check259_0 check259_1 run260
theorem run258 : Run 3113510400 310 13 258 := join check258_0 check258_1 run259
theorem run257 : Run 3113510400 310 13 257 := join check257_0 check257_1 run258
theorem run256 : Run 3113510400 310 13 256 := join check256_0 check256_1 run257
theorem run255 : Run 3113510400 310 13 255 := join check255_0 check255_1 run256
theorem run254 : Run 3113510400 310 13 254 := join check254_0 check254_1 run255
theorem run253 : Run 3113510400 310 13 253 := join check253_0 check253_1 run254
theorem run252 : Run 3113510400 310 13 252 := join check252_0 check252_1 run253
theorem run251 : Run 3113510400 310 13 251 := join check251_0 check251_1 run252
theorem run250 : Run 3113510400 310 13 250 := join check250_0 check250_1 run251
theorem run249 : Run 3113510400 310 13 249 := join check249_0 check249_1 run250
theorem run248 : Run 3113510400 310 13 248 := join check248_0 check248_1 run249
theorem run247 : Run 3113510400 310 13 247 := join check247_0 check247_1 run248
theorem run246 : Run 3113510400 310 13 246 := join check246_0 check246_1 run247
theorem run245 : Run 3113510400 310 13 245 := join check245_0 check245_1 run246
theorem run244 : Run 3113510400 310 13 244 := join check244_0 check244_1 run245
theorem run243 : Run 3113510400 310 13 243 := join check243_0 check243_1 run244
theorem run242 : Run 3113510400 310 13 242 := join check242_0 check242_1 run243
theorem run241 : Run 3113510400 310 13 241 := join check241_0 check241_1 run242
theorem run240 : Run 3113510400 310 13 240 := join check240_0 check240_1 run241
theorem run239 : Run 3113510400 310 13 239 := join check239_0 check239_1 run240
theorem run238 : Run 3113510400 310 13 238 := join check238_0 check238_1 run239
theorem run237 : Run 3113510400 310 13 237 := join check237_0 check237_1 run238
theorem run236 : Run 3113510400 310 13 236 := join check236_0 check236_1 run237
theorem run235 : Run 3113510400 310 13 235 := join check235_0 check235_1 run236
theorem run234 : Run 3113510400 310 13 234 := join check234_0 check234_1 run235
theorem run233 : Run 3113510400 310 13 233 := join check233_0 check233_1 run234
theorem run232 : Run 3113510400 310 13 232 := join check232_0 check232_1 run233
theorem run231 : Run 3113510400 310 13 231 := join check231_0 check231_1 run232
theorem run230 : Run 3113510400 310 13 230 := join check230_0 check230_1 run231
theorem run229 : Run 3113510400 310 13 229 := join check229_0 check229_1 run230
theorem run228 : Run 3113510400 310 13 228 := join check228_0 check228_1 run229
theorem run227 : Run 3113510400 310 13 227 := join check227_0 check227_1 run228
theorem run226 : Run 3113510400 310 13 226 := join check226_0 check226_1 run227
theorem run225 : Run 3113510400 310 13 225 := join check225_0 check225_1 run226
theorem run224 : Run 3113510400 310 13 224 := join check224_0 check224_1 run225
theorem run223 : Run 3113510400 310 13 223 := join check223_0 check223_1 run224
theorem run222 : Run 3113510400 310 13 222 := join check222_0 check222_1 run223
theorem run221 : Run 3113510400 310 13 221 := join check221_0 check221_1 run222
theorem run220 : Run 3113510400 310 13 220 := join check220_0 check220_1 run221
theorem run219 : Run 3113510400 310 13 219 := join check219_0 check219_1 run220
theorem run218 : Run 3113510400 310 13 218 := join check218_0 check218_1 run219
theorem run217 : Run 3113510400 310 13 217 := join check217_0 check217_1 run218
theorem run216 : Run 3113510400 310 13 216 := join check216_0 check216_1 run217
theorem run215 : Run 3113510400 310 13 215 := join check215_0 check215_1 run216
theorem run214 : Run 3113510400 310 13 214 := join check214_0 check214_1 run215
theorem run213 : Run 3113510400 310 13 213 := join check213_0 check213_1 run214
theorem run212 : Run 3113510400 310 13 212 := join check212_0 check212_1 run213
theorem run211 : Run 3113510400 310 13 211 := join check211_0 check211_1 run212
theorem run210 : Run 3113510400 310 13 210 := join check210_0 check210_1 run211
theorem run209 : Run 3113510400 310 13 209 := join check209_0 check209_1 run210
theorem run208 : Run 3113510400 310 13 208 := join check208_0 check208_1 run209
theorem run207 : Run 3113510400 310 13 207 := join check207_0 check207_1 run208
theorem run206 : Run 3113510400 310 13 206 := join check206_0 check206_1 run207
theorem run205 : Run 3113510400 310 13 205 := join check205_0 check205_1 run206
theorem run204 : Run 3113510400 310 13 204 := join check204_0 check204_1 run205
theorem run203 : Run 3113510400 310 13 203 := join check203_0 check203_1 run204
theorem run202 : Run 3113510400 310 13 202 := join check202_0 check202_1 run203
theorem run201 : Run 3113510400 310 13 201 := join check201_0 check201_1 run202
theorem run200 : Run 3113510400 310 13 200 := join check200_0 check200_1 run201
theorem run199 : Run 3113510400 310 13 199 := join check199_0 check199_1 run200
theorem run198 : Run 3113510400 310 13 198 := join check198_0 check198_1 run199
theorem run197 : Run 3113510400 310 13 197 := join check197_0 check197_1 run198
theorem run196 : Run 3113510400 310 13 196 := join check196_0 check196_1 run197
theorem run195 : Run 3113510400 310 13 195 := join check195_0 check195_1 run196
theorem run194 : Run 3113510400 310 13 194 := join check194_0 check194_1 run195
theorem run193 : Run 3113510400 310 13 193 := join check193_0 check193_1 run194
theorem run192 : Run 3113510400 310 13 192 := join check192_0 check192_1 run193
theorem run191 : Run 3113510400 310 13 191 := join check191_0 check191_1 run192
theorem run190 : Run 3113510400 310 13 190 := join check190_0 check190_1 run191
theorem run189 : Run 3113510400 310 13 189 := join check189_0 check189_1 run190
theorem run188 : Run 3113510400 310 13 188 := join check188_0 check188_1 run189
theorem run187 : Run 3113510400 310 13 187 := join check187_0 check187_1 run188
theorem run186 : Run 3113510400 310 13 186 := join check186_0 check186_1 run187
theorem run185 : Run 3113510400 310 13 185 := join check185_0 check185_1 run186
theorem run184 : Run 3113510400 310 13 184 := join check184_0 check184_1 run185
theorem run183 : Run 3113510400 310 13 183 := join check183_0 check183_1 run184
theorem run182 : Run 3113510400 310 13 182 := join check182_0 check182_1 run183
theorem run181 : Run 3113510400 310 13 181 := join check181_0 check181_1 run182
theorem run180 : Run 3113510400 310 13 180 := join check180_0 check180_1 run181
theorem run179 : Run 3113510400 310 13 179 := join check179_0 check179_1 run180
theorem run178 : Run 3113510400 310 13 178 := join check178_0 check178_1 run179
theorem run177 : Run 3113510400 310 13 177 := join check177_0 check177_1 run178
theorem run176 : Run 3113510400 310 13 176 := join check176_0 check176_1 run177
theorem run175 : Run 3113510400 310 13 175 := join check175_0 check175_1 run176
theorem run174 : Run 3113510400 310 13 174 := join check174_0 check174_1 run175
theorem run173 : Run 3113510400 310 13 173 := join check173_0 check173_1 run174
theorem run172 : Run 3113510400 310 13 172 := join check172_0 check172_1 run173
theorem run171 : Run 3113510400 310 13 171 := join check171_0 check171_1 run172
theorem run170 : Run 3113510400 310 13 170 := join check170_0 check170_1 run171
theorem run169 : Run 3113510400 310 13 169 := join check169_0 check169_1 run170
theorem run168 : Run 3113510400 310 13 168 := join check168_0 check168_1 run169
theorem run167 : Run 3113510400 310 13 167 := join check167_0 check167_1 run168
theorem run166 : Run 3113510400 310 13 166 := join check166_0 check166_1 run167
theorem run165 : Run 3113510400 310 13 165 := join check165_0 check165_1 run166
theorem run164 : Run 3113510400 310 13 164 := join check164_0 check164_1 run165
theorem run163 : Run 3113510400 310 13 163 := join check163_0 check163_1 run164
theorem run162 : Run 3113510400 310 13 162 := join check162_0 check162_1 run163
theorem run161 : Run 3113510400 310 13 161 := join check161_0 check161_1 run162
theorem run160 : Run 3113510400 310 13 160 := join check160_0 check160_1 run161
theorem run159 : Run 3113510400 310 13 159 := join check159_0 check159_1 run160
theorem run158 : Run 3113510400 310 13 158 := join check158_0 check158_1 run159
theorem run157 : Run 3113510400 310 13 157 := join check157_0 check157_1 run158
theorem run156 : Run 3113510400 310 13 156 := join check156_0 check156_1 run157
theorem run155 : Run 3113510400 310 13 155 := join check155_0 check155_1 run156
theorem run154 : Run 3113510400 310 13 154 := join check154_0 check154_1 run155
theorem run153 : Run 3113510400 310 13 153 := join check153_0 check153_1 run154
theorem run152 : Run 3113510400 310 13 152 := join check152_0 check152_1 run153
theorem run151 : Run 3113510400 310 13 151 := join check151_0 check151_1 run152
theorem run150 : Run 3113510400 310 13 150 := join check150_0 check150_1 run151
theorem run149 : Run 3113510400 310 13 149 := join check149_0 check149_1 run150
theorem run148 : Run 3113510400 310 13 148 := join check148_0 check148_1 run149
theorem run147 : Run 3113510400 310 13 147 := join check147_0 check147_1 run148
theorem run146 : Run 3113510400 310 13 146 := join check146_0 check146_1 run147
theorem run145 : Run 3113510400 310 13 145 := join check145_0 check145_1 run146
theorem run144 : Run 3113510400 310 13 144 := join check144_0 check144_1 run145
theorem run143 : Run 3113510400 310 13 143 := join check143_0 check143_1 run144
theorem run142 : Run 3113510400 310 13 142 := join check142_0 check142_1 run143
theorem run141 : Run 3113510400 310 13 141 := join check141_0 check141_1 run142
theorem run140 : Run 3113510400 310 13 140 := join check140_0 check140_1 run141
theorem run139 : Run 3113510400 310 13 139 := join check139_0 check139_1 run140
theorem run138 : Run 3113510400 310 13 138 := join check138_0 check138_1 run139
theorem run137 : Run 3113510400 310 13 137 := join check137_0 check137_1 run138
theorem run136 : Run 3113510400 310 13 136 := join check136_0 check136_1 run137
theorem run135 : Run 3113510400 310 13 135 := join check135_0 check135_1 run136
theorem run134 : Run 3113510400 310 13 134 := join check134_0 check134_1 run135
theorem run133 : Run 3113510400 310 13 133 := join check133_0 check133_1 run134
theorem run132 : Run 3113510400 310 13 132 := join check132_0 check132_1 run133
theorem run131 : Run 3113510400 310 13 131 := join check131_0 check131_1 run132
theorem run130 : Run 3113510400 310 13 130 := join check130_0 check130_1 run131
theorem run129 : Run 3113510400 310 13 129 := join check129_0 check129_1 run130
theorem run128 : Run 3113510400 310 13 128 := join check128_0 check128_1 run129
theorem run127 : Run 3113510400 310 13 127 := join check127_0 check127_1 run128
theorem run126 : Run 3113510400 310 13 126 := join check126_0 check126_1 run127
theorem run125 : Run 3113510400 310 13 125 := join check125_0 check125_1 run126
theorem run124 : Run 3113510400 310 13 124 := join check124_0 check124_1 run125
theorem run123 : Run 3113510400 310 13 123 := join check123_0 check123_1 run124
theorem run122 : Run 3113510400 310 13 122 := join check122_0 check122_1 run123
theorem run121 : Run 3113510400 310 13 121 := join check121_0 check121_1 run122
theorem run120 : Run 3113510400 310 13 120 := join check120_0 check120_1 run121
theorem run119 : Run 3113510400 310 13 119 := join check119_0 check119_1 run120
theorem run118 : Run 3113510400 310 13 118 := join check118_0 check118_1 run119
theorem run117 : Run 3113510400 310 13 117 := join check117_0 check117_1 run118
theorem run116 : Run 3113510400 310 13 116 := join check116_0 check116_1 run117
theorem run115 : Run 3113510400 310 13 115 := join check115_0 check115_1 run116
theorem run114 : Run 3113510400 310 13 114 := join check114_0 check114_1 run115
theorem run113 : Run 3113510400 310 13 113 := join check113_0 check113_1 run114
theorem run112 : Run 3113510400 310 13 112 := join check112_0 check112_1 run113
theorem run111 : Run 3113510400 310 13 111 := join check111_0 check111_1 run112
theorem run110 : Run 3113510400 310 13 110 := join check110_0 check110_1 run111
theorem run109 : Run 3113510400 310 13 109 := join check109_0 check109_1 run110
theorem run108 : Run 3113510400 310 13 108 := join check108_0 check108_1 run109
theorem run107 : Run 3113510400 310 13 107 := join check107_0 check107_1 run108
theorem run106 : Run 3113510400 310 13 106 := join check106_0 check106_1 run107
theorem run105 : Run 3113510400 310 13 105 := join check105_0 check105_1 run106
theorem run104 : Run 3113510400 310 13 104 := join check104_0 check104_1 run105
theorem run103 : Run 3113510400 310 13 103 := join check103_0 check103_1 run104
theorem run102 : Run 3113510400 310 13 102 := join check102_0 check102_1 run103
theorem run101 : Run 3113510400 310 13 101 := join check101_0 check101_1 run102
theorem run100 : Run 3113510400 310 13 100 := join check100_0 check100_1 run101
theorem run99 : Run 3113510400 310 13 99 := join check99_0 check99_1 run100
theorem run98 : Run 3113510400 310 13 98 := join check98_0 check98_1 run99
theorem run97 : Run 3113510400 310 13 97 := join check97_0 check97_1 run98
theorem run96 : Run 3113510400 310 13 96 := join check96_0 check96_1 run97
theorem run95 : Run 3113510400 310 13 95 := join check95_0 check95_1 run96
theorem run94 : Run 3113510400 310 13 94 := join check94_0 check94_1 run95
theorem run93 : Run 3113510400 310 13 93 := join check93_0 check93_1 run94
theorem run92 : Run 3113510400 310 13 92 := join check92_0 check92_1 run93
theorem run91 : Run 3113510400 310 13 91 := join check91_0 check91_1 run92
theorem run90 : Run 3113510400 310 13 90 := join check90_0 check90_1 run91
theorem run89 : Run 3113510400 310 13 89 := join check89_0 check89_1 run90
theorem run88 : Run 3113510400 310 13 88 := join check88_0 check88_1 run89
theorem run87 : Run 3113510400 310 13 87 := join check87_0 check87_1 run88
theorem run86 : Run 3113510400 310 13 86 := join check86_0 check86_1 run87
theorem run85 : Run 3113510400 310 13 85 := join check85_0 check85_1 run86
theorem run84 : Run 3113510400 310 13 84 := join check84_0 check84_1 run85
theorem run83 : Run 3113510400 310 13 83 := join check83_0 check83_1 run84
theorem run82 : Run 3113510400 310 13 82 := join check82_0 check82_1 run83
theorem run81 : Run 3113510400 310 13 81 := join check81_0 check81_1 run82
theorem run80 : Run 3113510400 310 13 80 := join check80_0 check80_1 run81
theorem run79 : Run 3113510400 310 13 79 := join check79_0 check79_1 run80
theorem run78 : Run 3113510400 310 13 78 := join check78_0 check78_1 run79
theorem run77 : Run 3113510400 310 13 77 := join check77_0 check77_1 run78
theorem run76 : Run 3113510400 310 13 76 := join check76_0 check76_1 run77
theorem run75 : Run 3113510400 310 13 75 := join check75_0 check75_1 run76
theorem run74 : Run 3113510400 310 13 74 := join check74_0 check74_1 run75
theorem run73 : Run 3113510400 310 13 73 := join check73_0 check73_1 run74
theorem run72 : Run 3113510400 310 13 72 := join check72_0 check72_1 run73
theorem run71 : Run 3113510400 310 13 71 := join check71_0 check71_1 run72
theorem run70 : Run 3113510400 310 13 70 := join check70_0 check70_1 run71
theorem run69 : Run 3113510400 310 13 69 := join check69_0 check69_1 run70
theorem run68 : Run 3113510400 310 13 68 := join check68_0 check68_1 run69
theorem run67 : Run 3113510400 310 13 67 := join check67_0 check67_1 run68
theorem run66 : Run 3113510400 310 13 66 := join check66_0 check66_1 run67
theorem run65 : Run 3113510400 310 13 65 := join check65_0 check65_1 run66
theorem run64 : Run 3113510400 310 13 64 := join check64_0 check64_1 run65
theorem run63 : Run 3113510400 310 13 63 := join check63_0 check63_1 run64
theorem run62 : Run 3113510400 310 13 62 := join check62_0 check62_1 run63
theorem run61 : Run 3113510400 310 13 61 := join check61_0 check61_1 run62
theorem run60 : Run 3113510400 310 13 60 := join check60_0 check60_1 run61
theorem run59 : Run 3113510400 310 13 59 := join check59_0 check59_1 run60
theorem run58 : Run 3113510400 310 13 58 := join check58_0 check58_1 run59
theorem run57 : Run 3113510400 310 13 57 := join check57_0 check57_1 run58
theorem run56 : Run 3113510400 310 13 56 := join check56_0 check56_1 run57
theorem run55 : Run 3113510400 310 13 55 := join check55_0 check55_1 run56
theorem run54 : Run 3113510400 310 13 54 := join check54_0 check54_1 run55
theorem run53 : Run 3113510400 310 13 53 := join check53_0 check53_1 run54
theorem run52 : Run 3113510400 310 13 52 := join check52_0 check52_1 run53
theorem run51 : Run 3113510400 310 13 51 := join check51_0 check51_1 run52
theorem run50 : Run 3113510400 310 13 50 := join check50_0 check50_1 run51
theorem run49 : Run 3113510400 310 13 49 := join check49_0 check49_1 run50
theorem run48 : Run 3113510400 310 13 48 := join check48_0 check48_1 run49
theorem run47 : Run 3113510400 310 13 47 := join check47_0 check47_1 run48
theorem run46 : Run 3113510400 310 13 46 := join check46_0 check46_1 run47
theorem run45 : Run 3113510400 310 13 45 := join check45_0 check45_1 run46
theorem run44 : Run 3113510400 310 13 44 := join check44_0 check44_1 run45
theorem run43 : Run 3113510400 310 13 43 := join check43_0 check43_1 run44
theorem run42 : Run 3113510400 310 13 42 := join check42_0 check42_1 run43
theorem run41 : Run 3113510400 310 13 41 := join check41_0 check41_1 run42
theorem run40 : Run 3113510400 310 13 40 := join check40_0 check40_1 run41
theorem run39 : Run 3113510400 310 13 39 := join check39_0 check39_1 run40
theorem run38 : Run 3113510400 310 13 38 := join check38_0 check38_1 run39
theorem run37 : Run 3113510400 310 13 37 := join check37_0 check37_1 run38
theorem run36 : Run 3113510400 310 13 36 := join check36_0 check36_1 run37
theorem run35 : Run 3113510400 310 13 35 := join check35_0 check35_1 run36
theorem run34 : Run 3113510400 310 13 34 := join check34_0 check34_1 run35
theorem run33 : Run 3113510400 310 13 33 := join check33_0 check33_1 run34
theorem run32 : Run 3113510400 310 13 32 := join check32_0 check32_1 run33
theorem run31 : Run 3113510400 310 13 31 := join check31_0 check31_1 run32
theorem run30 : Run 3113510400 310 13 30 := join check30_0 check30_1 run31
theorem run29 : Run 3113510400 310 13 29 := join check29_0 check29_1 run30
theorem run28 : Run 3113510400 310 13 28 := join check28_0 check28_1 run29
theorem run27 : Run 3113510400 310 13 27 := join check27_0 check27_1 run28
theorem run26 : Run 3113510400 310 13 26 := join check26_0 check26_1 run27
theorem run25 : Run 3113510400 310 13 25 := join check25_0 check25_1 run26
theorem run24 : Run 3113510400 310 13 24 := join check24_0 check24_1 run25
theorem run23 : Run 3113510400 310 13 23 := join check23_0 check23_1 run24
theorem run22 : Run 3113510400 310 13 22 := join check22_0 check22_1 run23
theorem run21 : Run 3113510400 310 13 21 := join check21_0 check21_1 run22
theorem run20 : Run 3113510400 310 13 20 := join check20_0 check20_1 run21
theorem run19 : Run 3113510400 310 13 19 := join check19_0 check19_1 run20
theorem run18 : Run 3113510400 310 13 18 := join check18_0 check18_1 run19
theorem run17 : Run 3113510400 310 13 17 := join check17_0 check17_1 run18
theorem run16 : Run 3113510400 310 13 16 := join check16_0 check16_1 run17
theorem run15 : Run 3113510400 310 13 15 := join check15_0 check15_1 run16
theorem run14 : Run 3113510400 310 13 14 := join check14_0 check14_1 run15
theorem run13 : Run 3113510400 310 13 13 := join check13_0 check13_1 run14
theorem run12 : Run 3113510400 310 13 12 := join check12_0 check12_1 run13
end SunPatch

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 6000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 :=
  SunPatch.result (F:=3113510400) SunPatch.run12 (by decide) (by decide)
