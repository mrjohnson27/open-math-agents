import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Scott Patterson with OpenAI Codex. Adapted from sun-consecutive-lcm at 5cb1ddc.

-- DivisorNets
section
namespace SunNets

def Cover (X V W D : ℕ) : Prop :=
  ∀ n q : ℕ, 0 < q → V*q ≤ n → X*n ≤ W*q →
    ∃ d : ℕ, 0 < d ∧ d ∣ D ∧ d*q ≤ n ∧ X*n ≤ (X+1)*(d*q)

variable {X V W D : ℕ}

theorem one (X : ℕ) : Cover X 1 (X+1) 1 := by
  intro n q hq lo hi
  exact ⟨1, Nat.zero_lt_one, dvd_refl _, lo, by simpa using hi⟩

theorem stretch {u v : ℕ} (hx : 0 < X) (hu : 0 < u) (hv : 0 < v)
    (net : Cover X V W D) (join : X*(V*u) ≤ W*v) :
    Cover X (V*v) (W*u) (D*(u*v)) := by
  intro n q hq lo hi
  by_cases small : X*n ≤ W*(v*q)
  · rw [Nat.mul_assoc] at lo
    obtain ⟨d, hd, hdv, hlo, hhi⟩ := net n (v*q) (Nat.mul_pos hv hq) lo small
    refine ⟨d*v, Nat.mul_pos hd hv, Nat.mul_dvd_mul hdv (Nat.dvd_mul_left _ _), ?_, ?_⟩
    · rw [Nat.mul_assoc]; exact hlo
    · rw [Nat.mul_assoc d v q]; exact hhi
  · have lower : V*(u*q) ≤ n := by
      apply Nat.le_of_mul_le_mul_left _ hx
      calc
        X*(V*(u*q)) = X*(V*u)*q := by ac_rfl
        _ ≤ W*v*q := Nat.mul_le_mul_right q join
        _ = W*(v*q) := by ac_rfl
        _ ≤ X*n := by omega
    rw [Nat.mul_assoc W] at hi
    obtain ⟨d, hd, hdv, hlo, hhi⟩ := net n (u*q) (Nat.mul_pos hu hq) lower hi
    refine ⟨d*u, Nat.mul_pos hd hu, Nat.mul_dvd_mul hdv (Nat.dvd_mul_right _ _), ?_, ?_⟩
    · rw [Nat.mul_assoc]; exact hlo
    · rw [Nat.mul_assoc d u q]; exact hhi

def Chain (X : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Prop
  | [], U, V => U = 1 ∧ V = 1
  | (u,v)::ps, U, V =>
      ∃ a b, Chain X ps a b ∧ 0 < v ∧ v ≤ u ∧ X*(b*u) ≤ ((X+1)*a)*v ∧
        U = a*u ∧ V = b*v

theorem pairs {ps : List (ℕ × ℕ)} {U : ℕ} (hx : 0 < X) (c : Chain X ps U V) :
    Cover X V ((X+1)*U) (U*V) := by
  induction ps generalizing U V with
  | nil =>
    obtain ⟨rfl,rfl⟩ := c
    simpa using one X
  | cons d ps ih =>
    obtain ⟨u,v⟩ := d
    obtain ⟨a,b,cert,hv,hvu,join,rfl,rfl⟩ := c
    have h := stretch hx (Nat.lt_of_lt_of_le hv hvu) hv (ih cert) join
    rw [show (a*b)*(u*v) = a*u*(b*v) by ac_rfl, Nat.mul_assoc (X+1)] at h
    exact h

theorem factor {p : ℕ} (hx : 0 < X) (net : Cover X V W D)
    (hp : 0 < p) (join : X*(V*p) ≤ W) :
    Cover X V (W*p) (D*p) := by
  simpa only [Nat.mul_one] using
    stretch hx hp Nat.zero_lt_one net (by simpa only [Nat.mul_one] using join)

theorem powers (hx : 0 < X) (net : Cover X V W D) (join : X*(V*2) ≤ W)
    (t : ℕ) : Cover X V (W*2^t) (D*2^t) := by
  induction t with
  | zero => simpa using net
  | succ t ih =>
    have h1 : W ≤ W*2^t := Nat.le_mul_of_pos_right W (Nat.pow_pos (by decide))
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← Nat.mul_assoc]
    exact factor hx ih (by decide) (join.trans h1)

theorem extend {m : ℕ} (hx : 0 < X) (net : Cover X V W D) (hm : 0 < m)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → X*(V*p) ≤ W) :
    Cover X V (W*m) (D*m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases eq : m = 1
    · simpa [eq] using net
    obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd eq
    have cap := smooth p hp dvd
    obtain ⟨r,rfl⟩ := dvd
    have hr : 0 < r := Nat.pos_of_ne_zero (by intro z; rw [z,Nat.mul_zero] at hm; omega)
    have lt : r < p*r := by
      simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hr
    have small := ih r lt hr (fun g hg hd => smooth g hg (hd.trans (Nat.dvd_mul_left _ _)))
    have wide : W ≤ W*r := Nat.le_mul_of_pos_right _ hr
    have h := factor hx small hp.pos (cap.trans wide)
    rw [show W*(p*r) = W*r*p by ac_rfl, show D*(p*r) = D*r*p by ac_rfl]
    exact h

theorem ratio {ps : List (ℕ × ℕ)} {U m t : ℕ}
    (hx : 0 < X) (chain : Chain X ps U V) (wide : X*(V*2) ≤ (X+1)*U)
    (hm : 0 < m) (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    Cover X V ((X+1)*U*2^t*m) (U*V*2^t*m) := by
  apply extend hx (powers hx (pairs hx chain) wide t) hm
  intro p hp hd
  have v : X*V ≤ (X+1)*U := (Nat.mul_le_mul_left X
    (Nat.le_mul_of_pos_right V (by decide : 0 < 2))).trans wide
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul v (smooth p hp hd)

theorem addPoint {d : ℕ} (net : Cover X V W D) (hx : 0 < X)
    (hd : 0 < d) (dvd : d ∣ D) (join : X*d ≤ W) :
    Cover X V ((X+1)*d) D := by
  intro n q hq lo hi
  by_cases ok : X*n ≤ W*q
  · exact net _ _ hq lo ok
  refine ⟨d,hd,dvd,?_,by rwa [← Nat.mul_assoc]⟩
  apply Nat.le_of_mul_le_mul_left _ hx
  rw [← Nat.mul_assoc]
  exact (Nat.mul_le_mul_right q join).trans (by omega)

theorem start {d : ℕ} (X : ℕ) (hd : 0 < d) (dvd : d ∣ D) (low : d ≤ V) :
    Cover X V ((X+1)*d) D := by
  intro n q hq lo hi
  exact ⟨d,hd,dvd,(Nat.mul_le_mul_right q low).trans lo,by rwa [← Nat.mul_assoc]⟩

theorem cyclic {m t : ℕ} (hx : 0 < X) (net : Cover X V W D)
    (join : X*(V*2) ≤ W) (hm : 0 < m)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    Cover X V (W*2^t*m) (D*2^t*m) := by
  apply extend hx (powers hx net join t) hm
  intro p hp hd
  have v : X*V ≤ W := (Nat.mul_le_mul_left X
    (Nat.le_mul_of_pos_right V (by decide : 0 < 2))).trans join
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul v (smooth p hp hd)

theorem reciprocal {n q : ℕ} (net : Cover X V W D)
    (hx : 0 < X) (hD : 0 < D) (hn : 0 < n)
    (lo : (X+1)*D*q ≤ W*n) (hi : V*(X*n) ≤ (X+1)*D*q) :
    ∃ a : ℕ, 0 < a ∧ a ∣ D ∧ a*q ≤ n ∧ X*n ≤ (X+1)*(a*q) := by
  have top : X*((X+1)*D*q) ≤ W*(X*n) := by
    rw [show W*(X*n) = X*(W*n) by ac_rfl]
    exact Nat.mul_le_mul_left _ lo
  obtain ⟨d,hd,dvd,h₁,h₂⟩ := net _ _ (Nat.mul_pos hx hn) hi top
  obtain ⟨a,rfl⟩ := dvd
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,Nat.mul_zero] at hD; omega)
  refine ⟨a,ha,Nat.dvd_mul_left _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos hx (Nat.mul_pos (Nat.succ_pos X) hd))
    exact (show X*((X+1)*d)*(a*q) = X*((X+1)*(d*a)*q) by ac_rfl).le.trans
      (h₂.trans (show (X+1)*(d*(X*n)) = X*((X+1)*d)*n by ac_rfl).le)
  · apply Nat.le_of_mul_le_mul_left _ hd
    exact h₁.trans (show (X+1)*(d*a)*q = d*((X+1)*(a*q)) by ac_rfl).le

end SunNets
end

-- SunDescent
section
namespace SunDescent
open SunNets

theorem approximate {X V W D : ℕ} {z : ℚ} (net : Cover X V W D)
    (lo : (V : ℚ) ≤ z) (hi : (X : ℚ)*z ≤ W) :
    ∃ d : ℕ, 0 < d ∧ d ∣ D ∧ (d : ℚ) ≤ z ∧ (X : ℚ)*(z-d) ≤ z := by
  have hz : 0 ≤ z := le_trans (Nat.cast_nonneg V) lo
  let n := z.num.toNat
  let q := z.den
  have hq : 0 < q := z.den_pos
  have hqr : 0 < (q : ℚ) := by exact_mod_cast hq
  have h : (n : ℚ)/(q : ℚ) = z := by
    have he : (n : ℤ) = z.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hz)
    rw [← Int.cast_natCast, he]
    exact Rat.num_div_den z
  rw [← h] at lo hi ⊢
  rw [le_div_iff₀ hqr] at lo
  rw [← mul_div_assoc, div_le_iff₀ hqr] at hi
  obtain ⟨d,hd,dvd,low,high⟩ := net n q hq (by exact_mod_cast lo) (by exact_mod_cast hi)
  have dl : (d : ℚ) ≤ (n : ℚ)/q := (le_div_iff₀ hqr).2 (by exact_mod_cast low)
  have du : (X : ℚ)*((n : ℚ)/q) ≤ ((X : ℚ)+1)*d := by
    rw [← mul_div_assoc, div_le_iff₀ hqr, mul_assoc ((X : ℚ)+1)]
    exact_mod_cast high
  exact ⟨d,hd,dvd,dl,by linarith⟩

theorem solve {p q c R B ρ V : ℚ} (order : p < q)
    (lo : (q-p)*V ≤ B-p*R-(c-p)*ρ)
    (hi : (q-p)*V ≤ q*R-B-(q-c)*ρ) :
    ∃ u v : ℚ, V ≤ u ∧ V ≤ v ∧ u + v = R-ρ ∧ p*u + q*v = B-c*ρ := by
  have gap : 0 < q-p := sub_pos.mpr order
  let v := (B-p*R-(c-p)*ρ)/(q-p)
  have hv : (q-p)*v = B-p*R-(c-p)*ρ := by
    unfold v
    rw [mul_div_cancel₀ _ gap.ne']
  refine ⟨R-ρ-v,v,?_,?_,by ring,by linarith⟩
  · apply le_of_mul_le_mul_left _ gap
    linarith
  · apply le_of_mul_le_mul_left _ gap
    linarith

theorem step {X V W₁ W₂ D₁ D₂ R Z : ℕ} {p q c B A f ρ L : ℚ}
    (hx : 0 < X) (ha : 0 ≤ A) (hf : 2 ≤ f)
    (rle : (R : ℚ) ≤ A) (base : 2 ≤ ρ)
    (target : (X : ℚ)*ρ = (f-1)*A)
    (floorlo : (Z : ℚ)*X ≤ f*A) (floorhi : f*A < ((Z : ℚ)+1)*X)
    (order : p < q) (lp : |p-c| ≤ L) (lq : |q-c| ≤ L)
    (lo : (q-p)*(V : ℚ) ≤ B-p*R-(c-p)*ρ)
    (hi : (q-p)*(V : ℚ) ≤ q*R-B-(q-c)*ρ)
    (left : Cover X V W₁ D₁) (right : Cover X V W₂ D₂)
    (wide₁ : (X : ℚ)*A ≤ W₁) (wide₂ : (X : ℚ)*A ≤ W₂) :
    ∃ x y r : ℕ, 0 < x ∧ x ∣ D₁ ∧ 0 < y ∧ y ∣ D₂ ∧
      R + 2 = x + y + r ∧ Z ≤ 2*r ∧ r ≤ Z ∧
      f * |(B-p*((x : ℚ)-1)-q*((y : ℚ)-1))-c*r| ≤ L*(r : ℚ) := by
  have xpos : 0 < (X : ℚ) := by exact_mod_cast hx
  have vpos : 0 ≤ (V : ℚ) := Nat.cast_nonneg _
  obtain ⟨u,v,hu,hv,mass,moment⟩ := solve order lo hi
  obtain ⟨x,px,dx,sx,ex⟩ := approximate (z := 1+u) left (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith : 1+u ≤ A) xpos.le).trans wide₁)
  obtain ⟨y,py,dy,sy,ey⟩ := approximate (z := 1+v) right (by linarith)
    ((mul_le_mul_of_nonneg_left (by linarith : 1+v ≤ A) xpos.le).trans wide₂)
  let a : ℚ := 1+u-x
  let b : ℚ := 1+v-y
  have pa : 0 ≤ a := sub_nonneg.mpr sx
  have pb : 0 ≤ b := sub_nonneg.mpr sy
  have err : (X : ℚ)*(a+b) ≤ A := by unfold a b; linarith
  have sub : x+y ≤ R+2 := by
    have h : (x : ℚ)+y ≤ (R : ℚ)+2 := by linarith
    exact_mod_cast h
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le sub
  have hrq : (R : ℚ)+2 = (x : ℚ)+y+r := by exact_mod_cast hr
  have re : (r : ℚ) = ρ+a+b := by unfold a b; linarith
  have reX : (X : ℚ)*r = (f-1)*A + (X : ℚ)*(a+b) := by
    rw [re,← target]; ring
  have size : f*(a+b) ≤ (r : ℚ) := by
    have aux := mul_le_mul_of_nonneg_left err (by linarith : 0 ≤ f-1)
    apply le_of_mul_le_mul_left _ xpos
    linarith
  refine ⟨x,y,r,px,dx,py,dy,hr,?_,?_,?_⟩
  · have lower : (Z : ℚ) ≤ 2*r := by
      apply le_of_mul_le_mul_left _ xpos
      have h1 := mul_nonneg (by linarith : 0 ≤ f-2) ha
      have h2 := mul_nonneg xpos.le (add_nonneg pa pb)
      linarith
    exact_mod_cast lower
  · have upper : (r : ℚ) < (Z : ℚ)+1 := by
      apply lt_of_mul_lt_mul_left _ xpos.le
      linarith
    have : r < Z+1 := by exact_mod_cast upper
    omega
  · have iden : (B-p*((x : ℚ)-1)-q*((y : ℚ)-1))-c*r =
        (p-c)*a+(q-c)*b := by
      rw [re]; unfold a b; linarith
    rw [iden]
    have bound : |(p-c)*a+(q-c)*b| ≤ L*(a+b) := by
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul, abs_of_nonneg pa, abs_of_nonneg pb, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right lp pa) (mul_le_mul_of_nonneg_right lq pb)
    calc
      _ ≤ f*(L*(a+b)) := mul_le_mul_of_nonneg_left bound (by linarith)
      _ = L*(f*(a+b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left size ((abs_nonneg _).trans lp)

end SunDescent
end

-- SunDigits
section
namespace SunDigits

abbrev Digit := ℕ × ℕ

def width : List Digit → ℕ
  | [] => 1
  | (b, _) :: ds => b * width ds

def Ready (k G z j : ℕ) : ℕ → List Digit → Prop
  | P, [] => 2 ≤ z ∧ z < k ∧ j + 1 ≤ k ∧
      ∀ a : ℕ, 0 < a → a ≤ z → a * P ∣ G
  | P, (b, i) :: ds => 2 ≤ b ∧ i + 1 ≤ k ∧
      (∀ a : ℕ, 0 < a → a < 2*b → a * P ∣ G) ∧
      Ready k G z j (b*P) ds

def Place (G P b i e v : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ∣ G ∧ y ∣ G ∧
    x + y = (b+1)*P + e ∧ i*x + (i+1)*y = (i*b+(i+1))*P + v

def Reach (G z j : ℕ) : ℕ → List Digit → ℕ → ℕ → Prop
  | P, [], R, V => Place G P z j R V
  | P, (b, i) :: ds, R, V =>
      ∃ a v r w : ℕ, Place G P b i a v ∧ Reach G z j (b*P) ds r w ∧
        R = a + r ∧ V = v + w

private theorem place {G P b e u : ℕ} (i : ℕ) (hP : 0 < P)
    (hu : u < b) (h₁ : (b-u)*P ∣ G) (h₂ : (1+u+e)*P ∣ G) :
    Place G P b i (e*P) (((i+1)*e+u)*P) := by
  refine ⟨(b-u)*P, (1+u+e)*P, Nat.mul_pos (by omega) hP, Nat.mul_pos (by omega) hP,
    h₁, h₂, ?_, ?_⟩
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring

private theorem last_lt {G k z j P : ℕ} {ds : List Digit}
    (h : Ready k G z j P ds) : z < k := by
  induction ds generalizing P with
  | nil => exact h.2.1
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    exact ih (P := b*P) h.2.2.2

theorem window {k G z j P R : ℕ} {ds : List Digit} (hP : 0 < P)
    (h : Ready k G z j P ds) (hr : R < width ds) :
    ∃ Y : ℕ, Y ≤ k*R ∧ ∀ u : ℕ, u < width ds * z →
      Reach G z j P ds (R*P) ((Y+u)*P) := by
  induction ds generalizing P R with
  | nil =>
    simp only [width, Nat.one_mul] at hr ⊢
    obtain rfl : R = 0 := by omega
    obtain ⟨_, _, _, hdiv⟩ := h
    refine ⟨0, Nat.zero_le _, ?_⟩
    intro u hu
    simpa only [Reach, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
      place (G := G) (P := P) (e := 0) j hP hu
        (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨hb, hi, hdiv, htail⟩ := h
    have bp : 0 < b := by omega
    simp only [width] at hr ⊢
    have hr' : R / b < width ds := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm]; exact hr)
    obtain ⟨Y, hy, fill⟩ := ih (Nat.mul_pos bp hP) htail hr'
    refine ⟨(i+1)*(R%b)+b*Y, ?_, ?_⟩
    · calc
        _ ≤ k*(R%b)+b*(k*(R/b)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hy)
        _ = k * (R%b + b*(R/b)) := by ring
        _ = k * R := by rw [Nat.mod_add_div]
    intro u hu
    have hu' : u / b < width ds * z := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm _ b, ← Nat.mul_assoc]; exact hu)
    have eur := Nat.mod_lt R bp
    have eu := Nat.mod_lt u bp
    have top := place (G := G) (P := P) (e := R % b) i hP eu
      (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
    refine ⟨_, _, _, _, top, fill _ hu', ?_, ?_⟩
    · calc
        R*P = (R%b + b*(R/b))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring
    · calc
        _ = ((i+1)*(R%b)+b*Y+(u%b+b*(u/b)))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring

theorem interval {k G z j R V : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (hr : R < width ds)
    (lo : k*R ≤ V) (hi : V < width ds * z) :
    Reach G z j 1 ds R V := by
  obtain ⟨Y, hy, fill⟩ := window (by decide : 0 < 1) h hr
  have good := fill (V-Y) (by omega)
  rw [Nat.mul_one, Nat.mul_one, Nat.add_sub_of_le (hy.trans lo)] at good
  exact good

theorem correction {k G z j R B T : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (ht : T = width ds * z)
    (stop : 2*k*R + 2 ≤ T) (moment : B ≤ k*R) :
    Reach G z j 1 ds R (T/2+B) := by
  rw [Nat.mul_assoc] at stop
  apply interval h
  · by_contra hn
    have lower := Nat.mul_le_mul (Nat.le_of_not_lt hn) (Nat.le_of_lt (last_lt h))
    rw [Nat.mul_comm R k] at lower
    omega
  · omega
  · omega

end SunDigits
end

-- SunSchedule
section
namespace SunSchedule

open SunNets SunDigits

set_option maxHeartbeats 1200000 in
structure Region where
  cap : ℕ
  center : ℚ
  radius : ℚ

set_option maxHeartbeats 1200000 in
structure Pair where
  p : ℕ
  q : ℕ
  X : ℕ
  V : ℕ
  W₁ : ℕ
  W₂ : ℕ
  D₁ : ℕ
  D₂ : ℕ
  f : ℚ
  ρ : ℚ
  L : ℚ
  dest : Region

set_option maxHeartbeats 1200000 in
def Inside (a : Region) (R : ℕ) (B : ℤ) : Prop :=
  a.cap ≤ 2*R ∧ R ≤ a.cap ∧ |(B : ℚ)-a.center*R| ≤ a.radius*R

set_option maxHeartbeats 1200000 in
structure Legal (a : Region) (m : Pair) : Prop where
  xpos : 0 < m.X
  shrink : 2 ≤ m.f
  reserve : 2 ≤ m.ρ
  goal : (m.X : ℚ)*m.ρ = (m.f-1)*a.cap
  capLow : (m.dest.cap : ℚ)*m.X ≤ m.f*a.cap
  capHigh : m.f*a.cap < ((m.dest.cap : ℚ)+1)*m.X
  order : m.p < m.q
  distLow : |(m.p : ℚ)-m.dest.center| ≤ m.L
  distHigh : |(m.q : ℚ)-m.dest.center| ≤ m.L
  fits : m.L ≤ m.f*m.dest.radius
  gapLow : 0 ≤ a.center-a.radius-m.p
  gapHigh : 0 ≤ (m.q : ℚ)-a.center-a.radius
  shareLow : ((m.q : ℚ)-m.p)*m.V ≤
    (a.center-a.radius-m.p)*(a.cap/2:ℚ)-(m.dest.center-m.p)*m.ρ
  shareHigh : ((m.q : ℚ)-m.p)*m.V ≤
    ((m.q : ℚ)-a.center-a.radius)*(a.cap/2:ℚ)-((m.q : ℚ)-m.dest.center)*m.ρ
  netLow : Cover m.X m.V m.W₁ m.D₁
  netHigh : Cover m.X m.V m.W₂ m.D₂
  wideLow : (m.X : ℚ)*a.cap ≤ m.W₁
  wideHigh : (m.X : ℚ)*a.cap ≤ m.W₂

set_option maxHeartbeats 1200000 in
def remainder (B : ℤ) (m : Pair) (x y : ℕ) :=
  B - (m.p : ℤ)*((x : ℤ)-1) - (m.q : ℤ)*((y : ℤ)-1)

set_option maxHeartbeats 1200000 in
theorem advance {a : Region} {m : Pair} {R : ℕ} {B : ℤ}
    (h : Legal a m) (state : Inside a R B) :
    ∃ x y r : ℕ, 0 < x ∧ x ∣ m.D₁ ∧ 0 < y ∧ y ∣ m.D₂ ∧
       R+2=x+y+r ∧ Inside m.dest r (remainder B m x y) := by
  obtain ⟨hR,hA,moment⟩ := state
  have bound : (a.cap : ℚ) ≤ 2*(R : ℚ) := by exact_mod_cast hR
  have half : (a.cap : ℚ)/2 ≤ (R : ℚ) := by linarith
  obtain ⟨below,above⟩ := abs_le.mp moment
  have lo : ((m.q : ℚ)-m.p)*m.V ≤ (B : ℚ)-(m.p : ℚ)*R-(m.dest.center-m.p)*m.ρ := by
    have g := mul_le_mul_of_nonneg_left half h.gapLow
    linarith only [below,g,h.shareLow]
  have hi : ((m.q : ℚ)-m.p)*m.V ≤ (m.q : ℚ)*R-(B : ℚ)-((m.q : ℚ)-m.dest.center)*m.ρ := by
    have g := mul_le_mul_of_nonneg_left half h.gapHigh
    linarith only [above,g,h.shareHigh]
  obtain ⟨x,y,r,px,dx,py,dy,mass,lower,upper,err⟩ :=
    SunDescent.step (R := R) (Z := m.dest.cap) (A := a.cap) h.xpos (Nat.cast_nonneg _)
      h.shrink (by exact_mod_cast hA) h.reserve h.goal h.capLow h.capHigh
      (by exact_mod_cast h.order) h.distLow h.distHigh lo hi h.netLow h.netHigh
      h.wideLow h.wideHigh
  refine ⟨x,y,r,px,dx,py,dy,mass,lower,upper,?_⟩
  have fp : 0 < m.f := by linarith only [h.shrink]
  apply le_of_mul_le_mul_left _ fp
  unfold remainder
  push_cast
  refine err.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right h.fits (Nat.cast_nonneg _)

set_option maxHeartbeats 1200000 in
def Valid (k T : ℕ) : Region → List Pair → Prop
  | a, [] => 2*k*a.cap+2 ≤ T ∧ 0 ≤ a.center-a.radius ∧ a.center+a.radius ≤ k
  | a, m::ms => Legal a m ∧ Valid k T m.dest ms

set_option maxHeartbeats 1200000 in
def Realizes (G T z j : ℕ) (ds : List Digit) : List Pair → ℕ → ℤ → Prop
  | [], R, B => ∃ b : ℕ, B = (b : ℤ) ∧ Reach G z j 1 ds R (T/2+b)
  | m::ms, R, B => ∃ x y r : ℕ, 0 < x ∧ x ∣ m.D₁ ∧ 0 < y ∧ y ∣ m.D₂ ∧
      R+2=x+y+r ∧ Realizes G T z j ds ms r (remainder B m x y)

set_option maxHeartbeats 1200000 in
theorem realize {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B) :
    Realizes G T z j ds ms R B := by
  induction ms generalizing a R B with
  | nil =>
    obtain ⟨small,left,right⟩ := plan
    obtain ⟨_,cap,moment⟩ := initial
    obtain ⟨l,r⟩ := abs_le.mp moment
    have nonneg : (0 : ℚ) ≤ B := by
      linarith only [l,mul_nonneg left (Nat.cast_nonneg R)]
    have high : (B : ℚ) ≤ (k : ℚ)*R := by
      linarith only [r,mul_le_mul_of_nonneg_right right (Nat.cast_nonneg R)]
    have hb : 0 ≤ B := by exact_mod_cast nonneg
    have htop : B ≤ ((k*R : ℕ) : ℤ) := by
      have h' : B ≤ (k : ℤ)*(R : ℤ) := by exact_mod_cast high
      simpa using h'
    have enough : 2*k*R + 2 ≤ T :=
      (Nat.add_le_add_right (Nat.mul_le_mul_left (2*k) cap) 2).trans small
    exact ⟨B.toNat,(Int.toNat_of_nonneg hb).symm,
      SunDigits.correction digits period enough (by omega)⟩
  | cons m ms ih =>
    obtain ⟨h,tail⟩ := plan
    obtain ⟨x,y,r,px,dx,py,dy,mass,next⟩ := advance h initial
    exact ⟨x,y,r,px,dx,py,dy,mass,ih tail next⟩

end SunSchedule
end

-- SunTotals
section
namespace SunTotals

open SunDigits SunSchedule

structure Slot where
  site : ℕ
  modulus : ℕ
  base : ℕ

abbrev Row := ℕ × ℕ

def mass : List Row → ℕ
  | [] => 0
  | (_,x)::xs => x + mass xs

def moment : List Row → ℕ
  | [] => 0
  | (i,x)::xs => i*x + moment xs

def base : List Slot → List Row
  | [] => []
  | s::ss => (s.site,s.base)::base ss

def Accepts : List Slot → List Row → Prop
  | [], [] => True
  | s::ss, (i,x)::xs =>
    i = s.site ∧ 0 < x ∧ x ∣ s.modulus ∧ Accepts ss xs
  | _,_ => False

def digitsAt (G z j : ℕ) : ℕ → List Digit → List Slot
  | P, [] => [⟨j,G,z*P⟩, ⟨j+1,G,P⟩]
  | P, (b,i)::ds => ⟨i,G,b*P⟩ :: ⟨i+1,G,P⟩ :: digitsAt G z j (b*P) ds

def layout (G z j : ℕ) (ds : List Digit) : List Pair → List Slot
  | [] => digitsAt G z j 1 ds
  | m::ms => ⟨m.p,m.D₁,1⟩ :: ⟨m.q,m.D₂,1⟩ :: layout G z j ds ms

theorem reserved {G z j P R V : ℕ} {ds : List Digit}
    (h : Reach G z j P ds R V) :
    let slots := digitsAt G z j P ds
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      moment xs = moment (base slots) + V := by
  induction ds generalizing P R V with
  | nil =>
    obtain ⟨x,y,px,py,dx,dy,a,b⟩ := h
    refine ⟨[(j,x), (j+1,y)], ⟨rfl,px,dx,rfl,py,dy,trivial⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass,Nat.add_zero]
      rw [a]
      ring
    · simp only [digitsAt,base,moment,Nat.add_zero]
      rw [b]
      ring
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨a,v,r,w,⟨x,y,px,py,dx,dy,e,f⟩,tail,rfl,rfl⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih tail
    refine ⟨(i,x)::(i+1,y)::xs, ⟨rfl,px,dx,rfl,py,dy,fit⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass]
      rw [← Nat.add_assoc,e,me]
      ring
    · simp only [digitsAt,base,moment]
      rw [← Nat.add_assoc,f,mo]
      ring

theorem assemble {G T z j R : ℕ} {B : ℤ} {ds : List Digit} {ms : List Pair}
    (h : Realizes G T z j ds ms R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  induction ms generalizing R B with
  | nil =>
    obtain ⟨b,rfl,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := reserved g
    refine ⟨xs,fit,me,?_⟩
    rw [mo,layout]
    simp only [Nat.cast_add]
    ring
  | cons m ms ih =>
    obtain ⟨x,y,r,px,dx,py,dy,eqn,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih g
    refine ⟨(m.p,x)::(m.q,y)::xs,⟨rfl,px,dx,rfl,py,dy,fit⟩,?_,?_⟩
    · simp only [layout,base,mass]
      omega
    · simp only [layout,base,moment]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      rw [mo]
      unfold remainder
      ring

def atStart (s : ℕ) : List Row → ℕ
  | [] => 0
  | (i,x)::xs => (s+i)*x + atStart s xs

theorem split (s : ℕ) (xs : List Row) :
    atStart s xs = mass xs * s + moment xs := by
  induction xs with
  | nil => simp [atStart,mass,moment]
  | cons d xs ih =>
    obtain ⟨i,x⟩ := d
    simp only [atStart,mass,moment,ih]
    ring

theorem totals {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B ∧
      ∀ s : ℕ, (atStart s xs : ℤ) =
        (atStart s (base slots) : ℤ) + R * (s : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  obtain ⟨xs,fit,me,mo⟩ := assemble (realize digits period plan initial)
  refine ⟨xs,fit,me,mo,?_⟩
  intro s
  rw [split,split,me]
  simp only [Nat.cast_add,Nat.cast_mul]
  rw [mo]
  ring

end SunTotals
end

-- SunLayout
section
namespace SunLayout
open SunTotals SunDigits SunSchedule

private theorem graph {rs : List Row} (nd : (rs.map Prod.fst).Nodup) :
    ∃ f : ℕ → ℕ, ∀ x ∈ rs, f x.1 = x.2 := by
  induction rs with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    obtain ⟨g,hg⟩ := ih nd.2
    refine ⟨fun i => if i = x.1 then x.2 else g i, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | h
    · simp
    · have ne : y.1 ≠ x.1 := by
        intro e
        exact nd.1 (List.mem_map.mpr ⟨y,h,e⟩)
      simpa only [if_neg ne] using hg y h

private theorem transport {k : ℕ} {rs : List Row}
    (p : (rs.map Prod.fst).Perm (List.range k)) (f : ℕ → ℕ) :
    (∑ i : Fin k, f i.val) = ((rs.map Prod.fst).map f).sum := by
  rw [Fin.sum_univ_eq_sum_range, ← List.toFinset_range, List.sum_toFinset f List.nodup_range]
  exact (p.map f).sum_eq.symm

private theorem recover {rs : List Row} {f : ℕ → ℕ}
    (hg : ∀ x ∈ rs, f x.1 = x.2) :
    ((rs.map Prod.fst).map f).sum = mass rs ∧
    ((rs.map Prod.fst).map (fun i => f i * i)).sum = moment rs := by
  induction rs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,y⟩ := x
    obtain ⟨a,b⟩ := ih (fun t ht => hg t (List.mem_cons_of_mem _ ht))
    have eq : f i = y := hg (i,y) (by simp)
    simp only [List.map_cons,List.sum_cons,eq,a,b,mass,moment,Nat.mul_comm y i,and_self]

theorem vector {k : ℕ} {rs : List Row}
    (p : (rs.map Prod.fst).Perm (List.range k)) :
    ∃ a : Fin k → ℕ, (∀ i, (i.val, a i) ∈ rs) ∧
      (∀ i x, (Fin.val i, x) ∈ rs → a i = x) ∧
      (∑ i, a i) = mass rs ∧ (∑ i, a i * i.val) = moment rs := by
  obtain ⟨f,hf⟩ := graph (p.nodup_iff.mpr List.nodup_range)
  obtain ⟨m,b⟩ := recover hf
  refine ⟨fun i => f i.val,?_,fun i x hx => hf (i.val,x) hx,
    (transport p f).trans m,(transport p (fun i => f i*i)).trans b⟩
  intro i
  have mem := p.mem_iff.mpr (List.mem_range.mpr i.isLt)
  obtain ⟨⟨u,x⟩,h,e⟩ := List.mem_map.mp mem
  change u = i.val at e
  subst u
  have q : f i.val = x := hf (i.val,x) h
  simpa only [q] using h

private theorem validSites {ss : List Slot} {rs : List Row} (h : Accepts ss rs) :
    rs.map Prod.fst = ss.map Slot.site ∧
    ∀ row ∈ rs, ∃ s ∈ ss, row.1 = s.site ∧ 0 < row.2 ∧ row.2 ∣ s.modulus := by
  induction ss generalizing rs with
  | nil =>
    cases rs with
    | nil => simp
    | cons => contradiction
  | cons s ss ih =>
    cases rs with
    | nil => contradiction
    | cons r rs =>
      obtain ⟨i,x⟩ := r
      obtain ⟨e,px,dx,h'⟩ := h
      obtain ⟨left,right⟩ := ih h'
      refine ⟨by simp only [List.map_cons,e,left],?_⟩
      intro row hr
      rcases List.mem_cons.mp hr with rfl | hm
      · exact ⟨s,List.mem_cons_self,e,px,dx⟩
      · obtain ⟨t,ht,g⟩ := right row hm
        exact ⟨t,List.mem_cons_of_mem _ ht,g⟩

private theorem add (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧
    moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

theorem fill {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (fixed : List Row)
    (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Perm
      (List.range k)) :
    let ss := layout G z j ds ms
    ∃ c : Fin k → ℕ,
      (∀ i x, (Fin.val i,x) ∈ fixed → c i = x) ∧
      (∀ i, (i.val,c i) ∈ fixed ∨
        ∃ s ∈ ss, i.val = s.site ∧ 0 < c i ∧ c i ∣ s.modulus) ∧
      (∑ i, c i) = mass fixed + mass (base ss) + R ∧
      ((∑ i, c i * i.val : ℕ) : ℤ) =
        (moment fixed : ℤ) + (moment (base ss) : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  obtain ⟨xs,fit,me,mo,_⟩ := totals digits period plan initial
  obtain ⟨sites,spec⟩ := validSites fit
  have p : ((fixed ++ xs).map Prod.fst).Perm (List.range k) := by
    rw [List.map_append,sites]
    exact perm
  obtain ⟨c,m,e,a₀,b₀⟩ := vector p
  refine ⟨c,fun i x hx => e i x (List.mem_append_left _ hx),?_,?_,?_⟩
  · intro i
    exact (List.mem_append.mp (m i)).imp_right (spec _)
  · rw [a₀,(add fixed xs).1,me,Nat.add_assoc]
  · rw [b₀,(add fixed xs).2,Nat.cast_add,mo]
    ring

end SunLayout
end

-- SunBlock
section
namespace SunBlock
open Finset SunDigits SunSchedule SunTotals SunLayout

def available {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  Nat.gcd (k-1).factorial (∏ t ∈ univ.erase i, (r+t.val))

def cap {k : ℕ} (i : Fin k) : ℕ :=
  i.val.factorial * (k-1-i.val).factorial

def Protected (k r : ℕ) (fixed : List Row) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
    (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      ∃ x : ℕ, (j.val,x) ∈ fixed ∧ p ^ (cap j).factorization p ∣ x

def Block (k n G₀ : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ c : Fin k → ℕ,
    (∀ i, 0 < c i ∧ (c i ∣ cap i ∨
      (c i ∣ Nat.lcm G₀ (cap i) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
      (50 ≤ k ∧ c i ∣ available r i))) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ c j) ∧
    (∑ i, c i) ≤ (k-1).factorial ∧
    (∑ i, c i) * r + (∑ i, c i * i.val) = n

theorem build {k n r G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (fixed : List Row) (hk : 50 ≤ k) (hr : 0 < r)
    (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Perm
      (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed →
      0 < x ∧ (x ∣ cap i ∨ x ∣ available r i))
    (flex : ∀ s ∈ layout G z j ds ms, ∀ i : Fin k, i.val = s.site →
      s.modulus ∣ available r i)
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (layout G z j ds ms)) + R ≤ (k-1).factorial)
    (target : (n : ℤ) = ↑((mass fixed + mass (base (layout G z j ds ms)) + R) * r) +
      (moment fixed : ℤ) + (moment (base (layout G z j ds ms)) : ℤ) +
      ((T/2 : ℕ) : ℤ) + B) : ∀ G₀, Block k n G₀ := by
  obtain ⟨c,pin,member,me,mo⟩ := fill fixed digits period plan initial perm
  intro G₀
  refine ⟨r,hr,c,?_,?_,me.trans_le small,?_⟩
  · intro i
    rcases member i with h | ⟨s,hs,e,pos,dvd⟩
    · obtain ⟨pos,allowed⟩ := already i (c i) h
      exact ⟨pos,allowed.imp_right (fun d => Or.inr ⟨hk,d⟩)⟩
    · exact ⟨pos,Or.inr (Or.inr ⟨hk,dvd_trans dvd (flex s hs i e)⟩)⟩
  · intro p hp pk
    obtain ⟨i,hmax,x,hx,dvd⟩ := guarded p hp pk
    refine ⟨i,hmax,?_⟩
    rw [pin i x hx]
    exact dvd
  · apply (Nat.cast_injective (R := ℤ))
    rw [Nat.cast_add,mo,me,target]
    ring

end SunBlock
end

-- SunFill
section
namespace SunFill
open SunTotals

def vacant (k : ℕ) (used : List ℕ) : List ℕ :=
  (List.range k).filter fun i => decide (i ∉ used)

def pad (k : ℕ) (used : List ℕ) : List Row := (vacant k used).map fun i => (i,1)

theorem pad_sites {k : ℕ} {used : List ℕ} :
    (pad k used).map Prod.fst = vacant k used := by
  simp [pad,Function.comp_def]

theorem complete {k : ℕ} {used : List ℕ}
    (fresh : used.Nodup) (bound : ∀ i ∈ used, i < k) :
    (vacant k used ++ used).Perm (List.range k) := by
  have dis : (vacant k used).Disjoint used := by
    apply List.disjoint_left.mpr
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have nd : (vacant k used).Nodup := List.nodup_range.filter _
  apply (List.perm_ext_iff_of_nodup (nd.append fresh dis) List.nodup_range).mpr
  intro a
  constructor
  · intro ha
    rcases List.mem_append.mp ha with l|u
    · exact (List.mem_filter.mp l).1
    · exact List.mem_range.mpr (bound a u)
  · intro ha
    apply List.mem_append.mpr
    by_cases mem : a ∈ used
    · exact Or.inr mem
    · exact Or.inl (List.mem_filter.mpr ⟨ha,decide_eq_true mem⟩)

theorem mass_append (a b : List Row) : mass (a ++ b) = mass a + mass b := by
  induction a with
  | nil => simp [mass]
  | cons j js ih =>
    obtain ⟨i,x⟩ := j
    simp only [List.cons_append,mass,ih,Nat.add_assoc]

theorem mass_pad (k : ℕ) (used : List ℕ) : mass (pad k used) = (pad k used).length := by
  unfold pad
  induction vacant k used with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,mass,List.length_cons,ih,Nat.add_comm]

theorem moment_bound {k : ℕ} (a : List Row) (h : ∀ i ∈ a.map Prod.fst, i < k) :
    moment a ≤ k * mass a := by
  induction a with
  | nil => simp [mass,moment]
  | cons j js ih =>
    obtain ⟨i,x⟩ := j
    have l : i < k := h i (List.mem_cons_self ..)
    have t : ∀ i ∈ js.map Prod.fst, i < k := fun j hj => h j (List.mem_cons_of_mem _ hj)
    rw [moment,mass,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x l.le) (ih t)

theorem base_sites (ss : List Slot) : (base ss).map Prod.fst = ss.map Slot.site := by
  induction ss with
  | nil => rfl
  | cons a ss ih => simp only [base,List.map_cons,ih]

theorem extend {k r : ℕ} {fixed : List Row} {ss : List Slot}
    (fresh : (fixed.map Prod.fst ++ ss.map Slot.site).Nodup)
    (bound : ∀ i ∈ fixed.map Prod.fst ++ ss.map Slot.site, i < k)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i)
    (protect : SunBlock.Protected k r fixed) :
    ∃ ext : List Row, (ext.map Prod.fst ++ ss.map Slot.site).Perm (List.range k) ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ ext → 0 < x ∧
        (x ∣ SunBlock.cap i ∨ x ∣ SunBlock.available r i)) ∧
      SunBlock.Protected k r ext ∧ mass ext + ss.length ≤ mass fixed + k ∧
      moment ext + moment (base ss) ≤ k * (mass ext + mass (base ss)) := by
  let used := fixed.map Prod.fst ++ ss.map Slot.site
  let e := pad k used ++ fixed
  have perm : (e.map Prod.fst ++ ss.map Slot.site).Perm (List.range k) := by
    dsimp only [e]
    rw [List.map_append,pad_sites,List.append_assoc]
    exact complete fresh bound
  refine ⟨e,perm,?_,?_,?_,?_⟩
  · intro i x hx
    rcases List.mem_append.mp hx with p | f
    · obtain ⟨_,_,h⟩ := List.mem_map.mp p
      have x1 := (Prod.mk.inj h).2
      subst x
      exact ⟨Nat.zero_lt_one,Or.inl (one_dvd _)⟩
    · exact ⟨(already i x f).1,Or.inl (already i x f).2⟩
  · intro p hp lt
    obtain ⟨j,m,x,u,v⟩ := protect p hp lt
    exact ⟨j,m,x,List.mem_append.mpr (Or.inr u),v⟩
  · have h := perm.length_eq
    rw [List.length_append,List.length_map,List.length_map,List.length_range] at h
    dsimp only [e] at h ⊢
    rw [List.length_append] at h
    rw [mass_append,mass_pad]
    omega
  · have cap (i : ℕ) (hi : i ∈ e.map Prod.fst ++ ss.map Slot.site) : i < k :=
      List.mem_range.mp (perm.mem_iff.mp hi)
    rw [Nat.mul_add]
    apply Nat.add_le_add
    · exact moment_bound e (fun i hi => cap i (List.mem_append.mpr (Or.inl hi)))
    · apply moment_bound
      rw [base_sites]
      exact fun i hi => cap i (List.mem_append.mpr (Or.inr hi))

end SunFill
end

-- SunSpacing
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1000000 in
def Fresh (A : Finset ℕ) (xs : List ℕ) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, x ∈ A

set_option maxHeartbeats 1000000 in
theorem Fresh.perm {A : Finset ℕ} {xs ys : List ℕ} (h : Fresh A xs) (g : xs.Perm ys) :
    Fresh A ys :=
  ⟨g.nodup_iff.mp h.1,fun i hi => h.2 i (g.symm.subset hi)⟩

set_option maxHeartbeats 1000000 in
theorem Fresh.merge {A : Finset ℕ} {xs ys : List ℕ}
    (h : Fresh A xs) (g : Fresh (A \ xs.toFinset) ys) : Fresh A (xs++ys) := by
  refine ⟨List.nodup_append.mpr ⟨h.1,g.1,?_⟩,?_⟩
  · intro i hi j hj e
    subst j
    exact (Finset.mem_sdiff.mp (g.2 i hj)).2 (List.mem_toFinset.mpr hi)
  · intro i hi
    rcases List.mem_append.mp hi with l|r
    · exact h.2 _ l
    · exact (Finset.mem_sdiff.mp (g.2 i r)).1

set_option maxHeartbeats 1000000 in
theorem Fresh.weaken {A B : Finset ℕ} {xs : List ℕ}
    (h : Fresh A xs) (sub : A ⊆ B) : Fresh B xs :=
  ⟨h.1,fun i hi => sub (h.2 i hi)⟩

set_option maxHeartbeats 1000000 in
theorem Fresh.initialPart {A : Finset ℕ} {xs ys : List ℕ}
    (h : Fresh A (xs++ys)) : Fresh A xs :=
  ⟨(List.nodup_append.mp h.1).1,fun i hi => h.2 i (List.mem_append_left _ hi)⟩

set_option maxHeartbeats 1000000 in
theorem Fresh.remaining {A : Finset ℕ} {xs : List ℕ} (h : Fresh A xs) :
    A.card ≤ (A \ xs.toFinset).card + xs.length := by
  rw [← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_card_sdiff_add_card

set_option maxHeartbeats 1000000 in
def Strip (k j : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, j ≤ a ∧ a+j < k

set_option maxHeartbeats 1000000 in
theorem outside {A : Finset ℕ} (size : 2 ≤ A.card) :
    ∃ p q : ℕ, p < q ∧ Fresh A [p,q] ∧ p+A.card ≤ q+1 ∧
      ∀ i ∈ A \ [p,q].toFinset, p < i ∧ i < q := by
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let p := A.min' ne
  let q := A.max' ne
  have p₁ : p ∈ A := Finset.min'_mem _ _
  have q₁ : q ∈ A := Finset.max'_mem _ _
  have sub : A ⊆ Icc p q := fun i hi => mem_Icc.mpr ⟨min'_le A i hi,le_max' A i hi⟩
  have span := card_le_card sub
  rw [Nat.card_Icc] at span
  have pq : p < q := by omega
  refine ⟨p,q,pq,⟨by simp [pq.ne],?_⟩,by omega,?_⟩
  · intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> assumption
  · intro i h
    obtain ⟨hi,no⟩ := mem_sdiff.mp h
    have range := mem_Icc.mp (sub hi)
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at no
    omega

set_option maxHeartbeats 1000000 in
def starts (A : Finset ℕ) : Finset ℕ := A.filter fun i => i+1 ∈ A

set_option maxHeartbeats 1000000 in
theorem startCount {k j : ℕ} {A : Finset ℕ} (room : 2*j ≤ k) (inStrip : Strip k j A) :
    2*A.card + 2*j ≤ k+1+(starts A).card := by
  let B := A.image Nat.succ
  have eq : A ∩ B = (starts A).image Nat.succ := by
    ext i
    constructor
    · intro h
      obtain ⟨ia,ib⟩ := mem_inter.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ib
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ia⟩,rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨xa,sxa⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨sxa,mem_image.mpr ⟨x,xa,rfl⟩⟩
  have sub : A ∪ B ⊆ Icc j (k-j) := by
    intro i hi
    apply mem_Icc.mpr
    rcases mem_union.mp hi with h|h
    · have g := inStrip _ h
      omega
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have g := inStrip _ ha
      omega
  have size := card_le_card sub
  rw [Nat.card_Icc] at size
  have e := card_union_add_card_inter A B
  rw [eq,card_image_of_injective _ Nat.succ_injective,
    show B.card=A.card from card_image_of_injective _ Nat.succ_injective] at e
  omega

set_option maxHeartbeats 1000000 in
def four (p D : ℕ) : List ℕ := [p,p+1,p+D,p+D+1]

set_option maxHeartbeats 1000000 in
theorem reserve {k s P D₀ : ℕ} {A : Finset ℕ}
    (length : 2 ≤ D₀) (wide : D₀+2*s+2*P+2 ≤ k)
    (count : k ≤ A.card+2*s+P) (interior : Strip k s A) :
    ∃ p D : ℕ, D₀ ≤ D ∧ D+2*s+2 ≤ k ∧ p+D+1 ≤ k-1 ∧ Fresh A (four p D) := by
  have e := startCount (by omega : 2*s ≤ k) interior
  obtain ⟨p,q,_,both,span,_⟩ := outside (show 2 ≤ (starts A).card by omega)
  obtain ⟨hp,hp'⟩ := mem_filter.mp (both.2 p (by simp))
  obtain ⟨hq,hq'⟩ := mem_filter.mp (both.2 q (by simp))
  have l := interior _ hp
  have u := interior _ hq'
  refine ⟨p,q-p,by omega,by omega,by omega,?_⟩
  rw [four,show p+(q-p)=q by omega]
  refine ⟨?_,?_⟩
  · simp
    omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption

end SunSpacing
end

-- SunPairing
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1200000 in
structure Pattern where
  k : ℕ
  P : ℕ
  s : ℕ
  g : ℕ
  J : ℕ
  D₀ : ℕ

set_option maxHeartbeats 1200000 in
structure Enough (z : Pattern) : Prop where
  positive : 1 ≤ z.g
  adjacent : 2 ≤ z.D₀
  space : z.D₀+2*z.s+2*z.P+2 ≤ z.k
  nested : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

set_option maxHeartbeats 1200000 in
structure Pair where
  p : ℕ
  q : ℕ

set_option maxHeartbeats 1200000 in
def sites : List Pair → List ℕ
  | [] => []
  | x::xs => x.p :: x.q :: sites xs

set_option maxHeartbeats 1200000 in
def Zone (z : Pattern) (j : ℕ) (x : Pair) : Prop :=
  x.p < x.q ∧ min j z.s ≤ x.p ∧ x.q+min j z.s < z.k ∧
    (j < z.s → x.p+z.k ≤ x.q+2*j+z.P+1) ∧
    (z.s ≤ j → x.p+z.g+2*(j-z.s) ≤ x.q)

set_option maxHeartbeats 1200000 in
def Links (z : Pattern) (j : ℕ) (x y : Pair) : Prop :=
  if j < z.s then x.p < y.p ∧ y.q < x.q else y.p < x.p ∧ x.q < y.q

set_option maxHeartbeats 1200000 in
def Sequence (z : Pattern) : ℕ → List Pair → Prop
  | _, [] => True
  | j, x::xs => Zone z j x ∧ (∀ y ∈ xs, Links z j x y) ∧ Sequence z (j+1) xs

set_option maxHeartbeats 1200000 in
theorem sites_append (xs ys : List Pair) :
    sites (xs++ys) = sites xs ++ sites ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,sites,ih]

set_option maxHeartbeats 1200000 in
theorem members {x : Pair} {xs : List Pair} (h : x ∈ xs) :
    x.p ∈ sites xs ∧ x.q ∈ sites xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | e
    · simp [sites]
    · obtain ⟨p,q⟩ := ih e
      simp [sites,p,q]

set_option maxHeartbeats 1200000 in
private theorem extend {xs : List Pair} {x : Pair} {z : Pattern} {j : ℕ}
    (start : z.s ≤ j) (seq : Sequence z j xs)
    (ord : Zone z (j+xs.length) x)
    (inside : ∀ y ∈ xs, x.p < y.p ∧ y.q < x.q) :
    Sequence z j (xs++[x]) := by
  induction xs generalizing j with
  | nil => exact ⟨ord,by simp,trivial⟩
  | cons y ys ih =>
    obtain ⟨zone,link,tail⟩ := seq
    refine ⟨zone,?_,ih (by omega) tail ?_ (fun w hw => inside w (List.mem_cons_of_mem _ hw))⟩
    · intro w hw
      rcases List.mem_append.mp hw with a | b
      · exact link w a
      · rw [List.mem_singleton] at b
        subst w
        rw [Links,if_neg (by omega)]
        exact inside y List.mem_cons_self
    · rw [show j+1+ys.length=j+(y::ys).length by simp;omega]
      exact ord

set_option maxHeartbeats 1200000 in
private theorem inner {A : Finset ℕ} {z : Pattern} {n : ℕ}
    (positive : 1 ≤ z.g) (inside : Strip z.k z.s A) (count : 2*n+z.g ≤ A.card+1) :
    ∃ xs : List Pair, xs.length=n ∧ Sequence z z.s xs ∧ Fresh A (sites xs) := by
  induction n generalizing A with
  | zero => exact ⟨[],rfl,trivial,by simp [Fresh,sites]⟩
  | succ n ih =>
    obtain ⟨p,q,pq,both,width,smaller⟩ := outside (show 2 ≤ A.card by omega)
    let B := A \ [p,q].toFinset
    have plenty : A.card ≤ B.card+2 := both.remaining
    have sub : B ⊆ A := sdiff_subset
    obtain ⟨xs,len,seq,fresh⟩ := ih (A := B) (fun i hi => inside i (sub hi)) (by omega)
    have lp := inside p (both.2 p (by simp))
    have uq := inside q (both.2 q (by simp))
    let x : Pair := ⟨p,q⟩
    have good : Zone z (z.s+xs.length) x := by
      dsimp [Zone,x]
      omega
    have prior : ∀ y ∈ xs, p < y.p ∧ y.q < q := by
      intro y hy
      obtain ⟨hp,hq⟩ := members hy
      exact ⟨(smaller _ (fresh.2 _ hp)).1,(smaller _ (fresh.2 _ hq)).2⟩
    refine ⟨xs++[x],by simp [len],extend le_rfl seq good prior,?_⟩
    rw [sites_append]
    exact (both.merge fresh).perm List.perm_append_comm

set_option maxHeartbeats 1200000 in
private theorem peel {z : Pattern} (ok : Enough z)
    {j n : ℕ} {A : Finset ℕ} (rem : j+n=z.s)
    (strip : Strip z.k j A) (count : z.k ≤ A.card+2*j+z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=n+z.J ∧ Sequence z j xs ∧
      z.D₀ ≤ D ∧ D+2*z.s+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧
      Fresh A (sites xs ++ four p D) := by
  induction n generalizing A j with
  | zero =>
    rw [Nat.add_zero] at rem
    subst j
    obtain ⟨p,D,lo,hi,room,good⟩ := reserve ok.adjacent ok.space count strip
    let B := A \ (four p D).toFinset
    have plenty : A.card ≤ B.card+4 := good.remaining
    have sub : B ⊆ A := sdiff_subset
    have total := ok.nested
    obtain ⟨xs,len,ord,spec⟩ := inner (z := z) (A := B) ok.positive
      (fun i hi => strip i (sub hi)) (by omega : 2*z.J+z.g ≤ B.card+1)
    exact ⟨xs,p,D,by omega,ord,lo,hi,room,(good.merge spec).perm List.perm_append_comm⟩
  | succ n ih =>
    have wide := ok.space
    obtain ⟨p,q,pq,both,width,smaller⟩ := outside (show 2 ≤ A.card by omega)
    let B := A \ [p,q].toFinset
    have plenty : A.card ≤ B.card+2 := both.remaining
    have lp := strip p (both.2 p (by simp))
    have uq := strip q (both.2 q (by simp))
    have restricted : Strip z.k (j+1) B := by
      intro i hi
      have both' := smaller i hi
      omega
    obtain ⟨xs,t,D,len,ord,lo,hi,room,spec⟩ := ih (by omega) restricted (by omega)
    let x : Pair := ⟨p,q⟩
    have good : Zone z j x := by
      dsimp [Zone,x]
      omega
    have prior : ∀ y ∈ xs, Links z j x y := by
      intro y hy
      obtain ⟨hp,hq⟩ := members hy
      rw [Links,if_pos (by omega)]
      exact ⟨(smaller _ (spec.initialPart.2 _ hp)).1,(smaller _ (spec.initialPart.2 _ hq)).2⟩
    refine ⟨x::xs,t,D,by simp; omega,⟨good,prior,ord⟩,lo,hi,room,?_⟩
    exact both.merge spec

set_option maxHeartbeats 1200000 in
theorem placement {z : Pattern} (ok : Enough z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2*z.s+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  have h : Fresh (Finset.range z.k) paid :=
    ⟨nd,fun i hi => Finset.mem_range.mpr (inBounds i hi)⟩
  let A := Finset.range z.k \ paid.toFinset
  have strip : Strip z.k 0 A := by
    intro i hi
    exact ⟨Nat.zero_le _,Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1⟩
  have bound := h.remaining
  rw [Finset.card_range] at bound
  have count : z.k ≤ A.card+2*0+z.P := by unfold A; omega
  obtain ⟨xs,p,D,len,ord,lo,hi,room,spec⟩ := peel ok (Nat.zero_add z.s) strip count
  exact ⟨xs,p,D,len,ord,lo,hi,room,h.merge spec⟩

end SunSpacing
end

-- SunFour
section
namespace SunFour

structure Endgame where
  F : ℕ
  p : ℕ
  D : ℕ
  L : ℕ
  U : ℕ
  N : ℕ
  a₀ : ℕ
  b₀ : ℕ

def Endgame.T (f : Endgame) : ℕ := f.a₀ + f.b₀

def Endgame.Z (f : Endgame) : ℕ := f.p * f.T + f.D * f.b₀ + f.T / 2

def Ready (f : Endgame) (K : ℕ) : Prop :=
  2 ≤ f.D ∧ f.p + f.D + 1 ≤ K ∧
  2*f.D*(f.L+1) + (2*f.p+1)*f.N ≤ 2*f.D*f.b₀ ∧
  2*f.D*f.b₀ + 2*K*f.N ≤ 2*f.D*f.U + (2*f.p+1)*f.N ∧
  2*f.D*(f.L+1) + 2*K*f.N ≤ 2*f.D*f.a₀ + (2*(f.p+f.D)+1)*f.N ∧
  2*f.D*f.a₀ + (2*(f.p+f.D)+1)*f.N ≤ 2*f.D*f.U

def Covers (F L U D : ℕ) : Prop :=
  ∀ a b : ℕ, L ≤ a → a ≤ U → L ≤ b → b ≤ U →
  ∀ h : ℤ, -(D : ℤ) ≤ 2*h → 2*h ≤ D →
  ∃ u x v y : ℕ, (0 < u ∧ u ∣ F) ∧ (0 < x ∧ x ∣ F) ∧
    (0 < v ∧ v ∣ F) ∧ (0 < y ∧ y ∣ F) ∧ u+x+v+y = a+b ∧
    ((D*(v+y)+x+y : ℕ) : ℤ) = ((D*b+(a+b)/2 : ℕ) : ℤ)+h

def Local (f : Endgame) : Prop :=
  ∀ a b : ℕ, f.L ≤ a → a ≤ f.U → f.L ≤ b → b ≤ f.U → a+b ≤ f.T+f.N →
  ∀ h : ℤ, -(f.D : ℤ) ≤ 2*h → 2*h ≤ f.D →
  ∃ u x v y : ℕ, (0 < u ∧ u ∣ f.F) ∧ (0 < x ∧ x ∣ f.F) ∧
    (0 < v ∧ v ∣ f.F) ∧ (0 < y ∧ y ∣ f.F) ∧ u+x+v+y = a+b ∧
    ((f.D*(v+y)+x+y : ℕ) : ℤ) = ((f.D*b+(a+b)/2 : ℕ) : ℤ)+h

theorem restrict {f : Endgame} (h : Covers f.F f.L f.U f.D) : Local f :=
  fun a b la ua lb ub _ => h a b la ua lb ub

private theorem nearest (D Y : ℤ) (hd : 0 < D) :
    ∃ b h : ℤ, Y = D*b+h ∧ -D ≤ 2*h ∧ 2*h ≤ D := by
  have i := Int.emod_nonneg (Y+D/2) hd.ne'
  have j := Int.emod_lt_of_pos (Y+D/2) hd
  have k := Int.mul_ediv_add_emod (Y+D/2) D
  refine ⟨(Y+D/2)/D,(Y+D/2)%D-D/2,?_,?_,?_⟩ <;> omega

private theorem fit {K p D L U N a₀ b₀ R B b h X Y : ℤ}
    (hp : 0 ≤ p) (hd : 2 ≤ D) (hk : p+D+1 ≤ K)
    (hb₁ : 2*D*(L+1) + (2*p+1)*N ≤ 2*D*b₀)
    (hb₂ : 2*D*b₀ + 2*K*N ≤ 2*D*U + (2*p+1)*N)
    (ha₁ : 2*D*(L+1) + 2*K*N ≤ 2*D*a₀ + (2*(p+D)+1)*N)
    (ha₂ : 2*D*a₀ + (2*(p+D)+1)*N ≤ 2*D*U)
    (hr : R ≤ N) (hz : 0 ≤ B) (hb : B ≤ K*R)
    (he : D*b₀ + X + B - p*R - Y = D*b+h)
    (hm : -D ≤ 2*h) (hp' : 2*h ≤ D)
    (ht : -1 ≤ 2*(Y-X)-R) (ht' : 2*(Y-X)-R ≤ 1) :
    L ≤ a₀+b₀+R-b ∧ a₀+b₀+R-b ≤ U ∧ L ≤ b ∧ b ≤ U := by
  have dp : 0 ≤ D := by omega
  have r := sub_nonneg.mpr hr
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! bad
    have hi := mul_le_mul_of_nonneg_left bad.le dp
    have d := mul_nonneg (show 0 ≤ 2*K-(2*(p+D)+1) by omega) r
    linarith only [d,ha₁,hd,hi,hb,he,hm,ht]
  · by_contra! bad
    have lo := mul_le_mul_of_nonneg_left (show U+1 ≤ a₀+b₀+R-b by omega) dp
    have d := mul_nonneg (show 0 ≤ 2*(p+D)+1 by omega) r
    linarith only [d,ha₂,hd,lo,hz,he,hp',ht']
  · by_contra! bad
    have hi := mul_le_mul_of_nonneg_left bad.le dp
    have d := mul_nonneg (show 0 ≤ 2*p+1 by omega) r
    linarith only [d,hb₁,hd,hi,hz,he,hp',ht']
  · by_contra! bad
    have lo := mul_le_mul_of_nonneg_left (show U+1 ≤ b by omega) dp
    have d := mul_nonneg (show 0 ≤ 2*K-(2*p+1) by omega) r
    linarith only [d,hb₂,hd,lo,hb,he,hm,ht]

theorem correctLocal {K R B : ℕ} {f : Endgame}
    (ok : Ready f K) (table : Local f)
    (hr : R ≤ f.N) (hb : B ≤ K*R) :
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ f.F) ∧ (0 < x ∧ x ∣ f.F) ∧
      (0 < v ∧ v ∣ f.F) ∧ (0 < y ∧ y ∣ f.F) ∧
      u+x+v+y = f.T+R ∧
      f.p*u + (f.p+1)*x + (f.p+f.D)*v + (f.p+f.D+1)*y = f.Z+B := by
  obtain ⟨hd,hk,hb₁,hb₂,ha₁,ha₂⟩ := ok
  let X := (↑(f.T/2) : ℤ)
  let Y := (↑((f.T+R)/2) : ℤ)
  obtain ⟨b,h,he,hm,hp⟩ := nearest f.D
    ((f.D : ℤ)*f.b₀ + X + B - (f.p : ℤ)*R - Y) (by omega)
  let a := (f.a₀ : ℤ)+f.b₀+R-b
  have fit' : (f.L : ℤ) ≤ a ∧ a ≤ f.U ∧ (f.L : ℤ) ≤ b ∧ b ≤ f.U := by
    apply fit (K := K) (p := f.p) (D := f.D) (N := f.N) (B := B)
      (h := h) (X := X) (Y := Y) (by omega) (by omega) (by omega)
    · exact_mod_cast hb₁
    · exact_mod_cast hb₂
    · exact_mod_cast ha₁
    · exact_mod_cast ha₂
    · exact_mod_cast hr
    · omega
    · exact_mod_cast hb
    · exact he
    · exact hm
    · exact hp
    · unfold X Y
      omega
    · unfold X Y
      omega
  have mass : a.toNat + b.toNat = f.T+R := by
    unfold a Endgame.T at *
    omega
  obtain ⟨u,x,v,y,hu,hx,hv,hy,hT,hZ⟩ :=
    table a.toNat b.toNat (by omega) (by omega) (by omega) (by omega) (by omega) h hm hp
  rw [mass] at hT hZ
  have be : (↑b.toNat : ℤ) = b := by omega
  refine ⟨u,x,v,y,hu,hx,hv,hy,hT,?_⟩
  apply Int.ofNat_inj.mp
  unfold Endgame.Z
  have hm' := congrArg (fun z : ℕ => (f.p : ℤ)*z) hT
  unfold X Y at he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,be] at hm' hZ ⊢
  linarith only [hm',he,hZ]

theorem correct {K R B : ℕ} {f : Endgame}
    (ok : Ready f K) (table : Covers f.F f.L f.U f.D)
    (hr : R ≤ f.N) (hb : B ≤ K*R) :
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ f.F) ∧ (0 < x ∧ x ∣ f.F) ∧
      (0 < v ∧ v ∣ f.F) ∧ (0 < y ∧ y ∣ f.F) ∧
      u+x+v+y = f.T+R ∧
      f.p*u + (f.p+1)*x + (f.p+f.D)*v + (f.p+f.D+1)*y = f.Z+B :=
  correctLocal ok (restrict table) hr hb

end SunFour
end

-- SunBaseline
section
namespace SunFour

theorem ceilBounds (x d : ℕ) (hd : 0 < d) :
    x ≤ d*((x+d-1)/d) ∧ d*((x+d-1)/d) < x+d := by
  have h := Nat.mod_add_div (x+d-1) d
  have r := Nat.mod_lt (x+d-1) hd
  omega

def baseline (F K p D L U N : ℕ) : Endgame :=
  ⟨F,p,D,L,U,N,L+1+((2*K-(2*(p+D)+1))*N+2*D-1)/(2*D),
     L+1+((2*p+1)*N+2*D-1)/(2*D)⟩

theorem ready {F K p D L U N : ℕ} (hd : 2 ≤ D) (hk : p+D+1 ≤ K)
    (cut : (L+2)*D + K*N ≤ U*D) :
    Ready (baseline F K p D L U N) K := by
  let j := 2*K-(2*(p+D)+1)
  have h : j+(2*(p+D)+1) = 2*K := by unfold j; omega
  have h' : j*N+(2*(p+D)+1)*N = 2*K*N := by rw [← Nat.add_mul,h]
  obtain ⟨a₁,a₂⟩ := ceilBounds (j*N) (2*D) (by omega)
  obtain ⟨b₁,b₂⟩ := ceilBounds ((2*p+1)*N) (2*D) (by omega)
  refine ⟨hd,hk,?_,?_,?_,?_⟩
  · dsimp [baseline]
    linarith only [b₁]
  · dsimp [baseline]
    linarith only [b₂,cut]
  · dsimp [baseline]
    linarith only [a₁,h']
  · dsimp [baseline]
    linarith only [a₂,h',cut]

theorem baselineBounds {K : ℕ} {f : Endgame} (h : Ready f K) :
    f.T ≤ 2*f.U ∧ f.Z ≤ K*f.T := by
  obtain ⟨hd,hk,_,hb,_,ha⟩ := h
  have h₁ := Nat.mul_le_mul_right f.N (show 2*f.p+1 ≤ 2*K by omega)
  have b : f.b₀ ≤ f.U := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*f.D by omega)
    omega
  have a : f.a₀ ≤ f.U := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*f.D by omega)
    omega
  have step := Nat.mul_le_mul_left f.D (show f.b₀ ≤ f.T by unfold Endgame.T; omega)
  have top := Nat.mul_le_mul_right f.T hk
  constructor
  · unfold Endgame.T
    omega
  · unfold Endgame.Z
    have half : f.T / 2 ≤ f.T := by omega
    linarith only [step,top,half]

theorem envelope {F K p D L U N : ℕ} (hd : 2 ≤ D) (hk : p+D+1 ≤ K) :
    ((baseline F K p D L U N).T+N)*D < (2*L+4)*D+K*N := by
  let j := 2*K-(2*(p+D)+1)
  have h : j+(2*(p+D)+1) = 2*K := by unfold j; omega
  have h' : j*N+(2*(p+D)+1)*N = 2*K*N := by rw [← Nat.add_mul,h]
  have a := (ceilBounds (j*N) (2*D) (by omega)).2
  have b := (ceilBounds ((2*p+1)*N) (2*D) (by omega)).2
  dsimp [Endgame.T,baseline]
  linarith only [a,b,h']

end SunFour
end

-- SunKernel
section
namespace SunPack

structure Data where
  F : Nat
  n : Nat
  forward : Nat
  reverse : Nat
  padding : Nat

def parts (d : Data) (t : Nat) : Nat :=
  d.forward &&& ((d.reverse <<< (13*t)) >>> (13*d.n))

def bit (E i : Nat) : Nat := if E.testBit (13*i) then 1 else 0

def reach (d : Data) (S t : Nat) : Nat :=
  (parts d t * parts d (S-t) + d.padding) >>> 12

def shifted (d : Data) (S t D j : Nat) : Nat :=
  (reach d S (t+j*D) >>> (13*j)) ||| (reach d S (t-j*D) <<< (13*j))

def missing (ask got : Nat) : Nat := ask ^^^ (ask &&& got)

def adjust (d : Data) (S t D J : Nat) : Nat → Nat → Bool
  | 0, ask => ask == 0
  | n+1, ask =>
    let next := missing ask (shifted d S t D (J-n))
    next == 0 || adjust d S t D J n next

def byDistance (d : Data) (S t J lo ask : Nat) : Nat → Bool
  | 0 => true
  | n+1 => n+1 < lo ||
    (adjust d S t (n+1) J J ask && byDistance d S t J lo ask n)

def byHeight (d : Data) (S J lo hi ask : Nat) : Nat → Bool
  | 0 => true
  | n+1 =>
    let t := S/2-n
    let rem := missing ask (reach d S t)
    (rem == 0 || byDistance d S t J (max lo (2*n)) rem hi) &&
      byHeight d S J lo hi ask n

structure Plan where
  d : Data
  L : Nat
  U : Nat
  J : Nat
  lo : Nat
  hi : Nat
  budget : Nat
  mask : Nat

def radius (p : Plan) (S : Nat) : Nat :=
  if S ≤ 2*p.L+4 then p.hi else min p.hi (p.budget / (S-(2*p.L+4)))

def askAt (p : Plan) (S : Nat) : Nat :=
  p.mask &&& ((1 <<< (13*(S-p.L+1)))-1)

def row (p : Plan) (S : Nat) : Bool :=
  let upper := radius p S
  byHeight p.d S p.J p.lo upper (askAt p S) (upper/2+1)

def batch (p : Plan) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => row p (start+n) && batch p start n

end SunPack
end

-- SunMasks
section
namespace SunPack

def plan23 : Plan :=
  ⟨⟨40548366802944000,1665,
    0x100000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000001000000000000000000000020000000000000001000000000200000080000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000000000000000000008000000000000000000000100000000000000000000000001000000000000000000000000000000000000000000800000000000000000000010008000000001000000000000000000040000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000100000000000000000000000000000000000200000000040000000000000000000000000000000000000040000000000000000000000800000000000000040000010000000000000000000000000000000000000000000000000001000000000000000000000000000000004000001000000000200000000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000000000040000000000000000000000000000200000080000000000000000000001000000000200000000000000010000000000000000000000000000000040000000000000000001000000000000000000000000000000000000000000000400000000000040000000008000000001000000000000000000000000000000000002000000000000000000000000000010000000000001000000000000100000000000000008000000000000000000000100000000000000008004000000000000000000000000000000000000000000001000000000000000000040000000000000000001000000000000000000000000000000000000000000800000000100000000000000000000002001000000000000000000000000010008000000000000000000000000000000000000000000000001000000000200000000000000000000004000001000000000000000000000000000000000000001000000000000000000040000000000000000000000000000000000000000000000008000000001000000000000000000000000010000000000001000000000000000000040000000000000000000000000000200000000040000010000000000000000000000000000000000000000000000002000000000000000100000000000000000000000001000000000000100000000000000000000000001000000400000000000000000000008000000000000000000000100000000000000000000000001000000000200000000040000000000000002000000000000000100000000000000000000000000000000000000000000040000010000000000001000000000000000000000000000000000000001000000000000000000000020010000000000000000000000000000000040000010000000000000000000000000100000000000000008000000001000000000200000000000000000000000000001000000000000000000000000010000004000000000000000200000000000000000000000000001000800000000000080000000000000000000001000000000000000000040000000000000000001000000400000000000000000000000000000001000000000000100000000000000008000000000000000000000100000040000010000000000000000800000000000000000000000000000000001000000000000000000040000000008000000000000000400000000000000000000000000000001000000000000100000000020010000000000000000000000200000000000000000008000000001000000000000000000040000000000000000000000000000000100000040000000000000000001000000000000000000000000010000000000001000000000000000000000000000000004000001000000000200000000000000010000000000001000000000000000000040000010000000000000000000000200000000000000000008000000000000000000200100000000000000000000000001000000000000000080040000000000000000000000000000000100000040000010000000000000000000000200000000000000000000000000001000000000000100000000000000008000000001000000000000000000000020000008000000001000000000000000000000000000000004000001000000400000000000000000010000000002000000000000000000000040000000008000000001000000000000000000000000010000000000001000000000000100000000000000000000000001000000000000000080040000000000000000001000000000200000000000000000000000000001000000000000100000040000000008000000000000000000200100000000000000000000000000000000400000000000040000010000000000001000800000000000000000000010000000000001000000000200000000000000010000000000000000000000200100000040000000000000000001000000000000100000000000000008004000000000000400000000000040000000000000000001000000000000100080000000000000000000001000000000000000000040000000008000000001000800000000000000040000010000000000000000000400200100000000000000000000000001000000000200000000000020000000000000001000000400000100000000000000000000000001000000000200000000000000010008000000001000000000000100000040000000000000002001000000000000100000040000000008004000000000000000000000000000000010000000000001000000000200000000000000010008004000000000000000000000000040000010000000000001000000000000000000040000000000000002001000800000000100000000000000008000000001000000000000100000040000010000000000001000000000200000000040000000000000000001000000400200000000000000010000000000000000800000200100000040000000000004000001000000000000100000000000010008000000001000000400000000080000020000008000000001000000400000000000040000000008000000001000000000200100000000020010000000000001000000000000000000040020010000000000001000000000000100000040000010008000000001000000400200000080000000000000004000001000000000000100080000000000008004000001000000000200000000040000010000000000001000000400200100000040000000008000000001000800000000100000000000010008000002001000000400000100000040020000000000000001000800000200000000040000010000004000001000000000200100000040000010008004000001000800000000000080040000010000000002001000000000200100000040020010008000000001000000400000100000040020010008000000001000000000200100080040000010008004002001000000000200100000040000010008004000001000800400200100000040000010008004002001000000400200100080040020010008004002001000800400200100080040020010008004002000,
    0x100080040020010008004002001000800400200100080040020010008004002001000800000200100080040020000008000002001000800400200000080040020000008000002001000000000200100080040020000008004002001000000000200000000040020010008000002000000800000200000000040020010008000002001000000000200100000000020000008004000000000000400200000080040020000008000002001000000000200000080000020000008000000001000000400200000000000000010008000002000000800000200100000040020000000000002000000000400200000000040000000008000002001000800000200000000000020000008000000001000000000200000080040000000000004002000000000000200000080000000000000004000001000800000200000000040020000008000002000000000000200000000000020010008000000000000000000200000000000020010000000002001000000000200000000040000000008000000000000800000200000000040000010000004000000000800000200000000040020000000000002000000000000200000080000000000008000002001000000400000000000000020000000000000001000800000200000000000000000008000000001000000000200000000000020000008000002000000000000200000000040000000000000002000000000400200100000000000000008000000000000000000200000000000020000008000000000000000000000000080040020000000000000001000000000200000000000020000000000000000000000000000000080040000000008000002000000000000200100000000000000008000002000000000000200000000040020000000000000001000000000200000000000000000000000002000000800000200000000000000010000000000001000000000200000000000000000000000002001000800000000000000000020000008000000000000000400200000000040000000008000000000000000000200000000000000000000004002000000000000200000000000000000008000000000000800000000000080040000000000000002000000000000200000000000000000008000002001000000000000000000000020000000000000001000000000200000000000020000000000000000000000400200000000000020000008000000000000800000000000000000000000000000002001000000000000000000040000000008000002000000000000200000000000000000000000000001000000000200000000000000000008004000000000000000200000000000000000000000002000000000000200000000000020000000000000000000000000200000000040000000008000000000000000000000100000000020000000000000000000800000200000080000000000000000000000000000000200000000040000010000000000000000000000200000000040000000000000002000000000000200000000000000000000000000001000000000000000000000020000008000002000000000000000000000000000000008004000000000000000200000000000000000000000002001000000000000000000040000000000000000001000000000000000000000020000008000000000000000000200000000000020000000000000001000000000200000080000000000000000000000000000000200000000000020000000000000000000000000200000000000000000008000002000000000000000000000000000000008000000000000000000200000000040000000000000000001000000000000000000000020010000000002000000000000200000000000000000000000000000000800000000000000040000000008000000000000000000200000000000000000000000000000000000400000000000000020000008000002000000000000000000000040000000000000002000000000000200000000000000000000000000000000800000200000000000000000008000000000000000000200000000000000000000004000000000000400200000000000000000000000000001000000000000000080000020000000000000000000000000200000000000000000000000000001000000000200000000040000000000000002000000000000000000000000020000008000000000000000000000000000000020010000000000000000000000200000000000000000000000000000000000000200000000000020000008000000000000000000000000000000000000000000002000000000000000100000000000000008000000001000000000200000000000000000000000002000000000000000000000040000000000000000000000800000200000000000000000000000002000000000000200000000000000000000000002000000000000000100000000000000000000000000000000000000000000000020000008000000001000000000000000000000000000008000000000000000000200000000000020000000000000000000000000200000000040000000000000000000000000000000000000000000000008000000000000000000200000000000000000000000000000000000000200000080000000000000000000001000000000200000000000000000000000000000000000000000000000040020000000000000000000000000200100000000000000000000002000000000400000000000000000000000000000000000000000200000000000000000008000000000000000000200000000000000000000000000000000000000000000080040000000000000002000000000000000000000040000000000000002000000000000200000000000020000000000000000000000000000100000000000000000000000000000000000200000000040000000008000000000000800000000000000000000000000000000000000000000200000000000000000008000000000000000000000000000000020000000000000001000000000200000000000000000000004000001000000000000000000000000000008000000000000000000000000000000000000000000002000000000000200000000000020000000000000000000000000000000000000000000000000000001000000000200000080000000000000000000000000000000200000000000000000000000000000000000000000000000000020000008000000000000000400000000000000000000008000000000000000000000000000000000000008000000001000000000000000000000000000000000002000000000000200000000000000000000000000000000000000200000000000000000000000002000000000000000000000000000000008000000000000000000200000000040020000000000000000000000400000000000000000000000000000000000000000200000000000000000000000002000000000000000000000040000000000000000000000000000200000000000000000000000000000000000000200000000000020000000000000000000000000000000000000000000000004000001000000000200000000000000010000000000000000000000200000000000000000008000000000000000000000000000000000000008000000000000000000000000000000000000000000002000,
    0x1ffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff⟩,
  128,1660,4,2,28,15300,
  0x10008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

def plan32 : Plan :=
  ⟨⟨182547200669950556504064000000,2660,
    0x1000000000000000000040000000000000000001000800000000000080000000000000000000000000000000200000000040000000000004000000000000000000000000040000000000000000001000000000000100000000000000000000000001000000000000000000000000010000000000000000000000000100000040000000000000000000000000000200000000000000010000000000000000000000000100000040000010000000000000000000000000000000000000000000000000000000000400000000000000000000000000000001000000000000000000000000000008000000001000000000000000000000000010008000000001000000000000000000000000000000000000001000000000000100000000000000008000000000000000400000000000000020010000000000000000000000200000000000000000000004000001000000000000000000000000000000000000001000000000000100080040000000000000000000000000000000000000040000000008000000000000000000000000000000000000000000000001000000000000000000040000010000000000000000800000000000000000000010000000000001000800000000000000000000000000000000000000000000000000000000000010000000000001000000000200000000040000000000000000001000000000000000000000000000000000000000000000000200000000000000010000000000000000000000000000000040000000000000000001000000000000100000000000000008000000000000000000000100000000000000000000000001000000000200000080000000000000000000001000000000000000000040020000000000000000000000400000000000040000000000000000001000000000000100000000000000000000002001000000000000000000000000000008000000000000000000000000000000000000000004000001000000000200100000000000010000000000000000000000000000000000000000008000002001000000000000000000000000010008000000000000000400000000000000000000000000000001000000000000100000000000000000000000000000000000200000000040000000008000000000000000000000000000000000010000000002000000000000000000000000000000000000000001000000000000100000040000000000000000001000000000000000000000020000000004000001000000000000000000000000010008000000000000000000000000000040000000000000000000000000000000000000040000000000000000001000000000000100000040000000000000000001000000000000000000000000000000004000000000000000200100000000000000000000000001000800000000000000000000000000000000000000000400200100000000000000008000000000000000000200000000000000010000000000001000000000000100000000000010000000000000000000000000000000000000010000000000000000800000200000000040000000000000000001000000000000000000040000000000000000001000000000000000000000020000000000000001000000000000000000040000000008000000000000000000000100000000000010000000000000000000000000000000040000000000000002000000000000200000000000000000008000000001000000400000000000000000000008004000001000000000000100000000000000000000000001000000000000000000000000010000000000001000000000000000000000000000008000000001000000000000100000000000000000000000000000000000000000000000000000000000000001000000400000000000040000010000000000000000000000200000000040000000000000000000000000000000000080000000010008000000001000000000000100000000000000008000000000000000400000100000000000000000000000001000000000000100000000000000000000002001000000000200000000000000000000000000001000800000000000000040000000000000002000000000000200100000000000000000000000000000000000000000000000000000008000000001000000000000000000040000010000000000000000000400000100000000000000000000000001000000000200000000040000000000000000000000000000000000000040000000000000000001000000000000000000000020010000000000001000000000200000080000000010000004000000000000000000000000000000010000000000001000800000000000000000000000000000000001000000000200000000000000000008000000000000000000000100000040000010000000000001000000000000000000000000000000004000000000800000000000000000000010008000000001000000000000000000040000000000000000000000000000000100080040000000000000000001000000000000100000000000000000000000001000000000000100080000000000000000000001000000000200000000040000000008000000000000000000000100000040000000000000000000000800000000000000040000010000000000000000000400200000000000000000000000000001000000000000000000000000000000004000001000000400200000000000020000000000000000000000000000000000000000010000000000001000000000000100000000000000008000000001000000000000000000040000000000000000001000000000200000080000000010000000000001000000000200100000000000010000000000000000000000000000000040000000000000000001000000000000000000000000000000004000000000000400000000000040000000008000000001000000000000000000000000000008000002000000000000200000000040000010000000000001000000000000100000000000010008000000000000000000000100000000000010008004000000000000000000000000000020000000000000001000000000000000000040000000000004000001000000000000000000040000010000000000000000800000000100000000000000000000002001000000000000000000040000010008000000000000000000200000000000000000000000000001000000000200100000000000000000004000001000000000000000000000000000000004000001000000000200000000040000000000000000000000000000000100000000000000008000000001000000400000000000000000010000000000001000000000000000000040000000008000000000000800000200000000040000010000000000001000000000000000000000000000000000002001000000400000100000000000000000000000001000000000000100000000020000000000000001000000400000000000000000000008000000000000000000000100000000000000000000000001000000400200000000040000000000000002001000000000000100000000000000008000000000000000000200000000040000010008000000001000000000000000080000000010000000000001000000000000000000000020010000000000000000000000000100000040000010000004000000000000000000100000000000000008000000001000000000200000000040000000000000000001000000000200000000000000010000004000000000000000200000000000000000000000000001000800000000000080040000010000000000001000000000000100000040000000000000000001000000400000000000000000000000000000001000800000200100000000000000008000000000000000000000100000040000010000000000000000800400000000000040000010000000000001000000000000000000040000000008000000000000000400000000000000000000000000000001000000000200100000000020010000000000001000000000200000000000000000008000000001000000000000100000040000000000004002000000000000000100000040000000000000000001000000000000000000000000010008004000001000000000000000080000000000000004000001000000000200000000000000010008000000001000000400000000000040000010000000000001000000000200000000000000010008000000000000000000200100000000020000000000000001000000000000000080040020000000000000000000000000000100000040000010000000000001000000000200000000040000000000004000001000000400000100000000000000008000000001000000000000000080000020000008000000001000000000000000000000000000008004000001000000400000100000000000010000004002000000000000000000000040000000008000002001000000000200100000000000010000000000001000000000200100000000000000000000000001000000400000000080040000000000000002001000000000200000000000000010000000000001000800000000100000040000000008000000000000000000200100000040000000000000000001000800400000000000040000010000000000001000800000000000000000000010000000000001000800000200000000040000010000000000000000000000200100000040000000000004000001000000000000100000000000010008004002000000000400000000000040000000008000000001000000000000100080000000000000000000001000000000200100000040000010008000000001000800000000000000040000010000000000000000000400200100000000020000008004000001000000000200000000000020000000000000001000000400000100000040000000000000000001000000400200000080000000010008000000001000000000000100080040000000000000002001000000000000100000040020000008004000001000000000000100000000000010000000000001000000000200000000000000010008004000001000000000200000080040020010000000000001000000000000000000040000000000000002001000800400000100080000000000008000000001000000400000100000040000010000000000001000800000200000000040000000000004000001000000400200000000000000010008000000001000800000200100000040000000000004000001000000000200100000000000010008000002001000000400000100080000020000008000000001000000400000000000040000010008004000001000000000200100000000020010000000002001000000000000000000040020010008000000001000800000000100000040000010008000000001000000400200000080040000010000004000001000000000000100080040000000008004000001000000000200000000040020010000000000001000800400200100000040000000008000002001000800000000100000040000010008000002001000000400000100000040020010000000000001000800000200100080040000010000004000001000000000200100000040000010008004000001000800000200100080040000010008000002001000000000200100000040020010008000000001000000400200100000040020010008004000001000000400200100080040000010008004002001000000400200100000040000010008004000001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002000,
    0x80040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100000040020010000004000001000800400000100080040020010000004002001000800400000100000040020010008004000001000800400000100000000020010008004000001000800000000100080000020010000004002001000800000200100000040020010000004000001000800000000100000040000010000004002001000800000200100000000000010008004000001000000400000100080000020010000004000001000000000200100080000020000000004000001000800400200100000000000010008004000000000800000000100000040020000000004002001000000000000100000040000010000004002000000800400000100000000020010000004000001000000000200100000000020010008004000000000000000000100080000000010008000000001000800000000100000040020010000004000000000000400000100000000020000008000002001000000400000100080000020010000000000001000800000000100000040000000000004000001000800000200100000000020010000000000000000800400000100000040000000000004000000000800000200100000000000010000004000001000000400000100000000020000000000002001000000400200100080000000000000004000000000000000000100000000000010008004002000000800000000100000040020010000000000000000800000000100000000000010000000000001000000000000100000040020000008004000001000000000000100080000000000000004002001000000000000100000000020010000000002000000800400000100000000000000000004000001000000400000100000000000000008000000000000800000000100000040020000008000000001000800400000000000000000010000004000000000000000200100000000020010000004000001000800000000100000000000000000000002001000000000000100000000020000000004000000000000400000000080040020010000000000001000000000000100000040000000000004000001000800000000000000000000010000004000000000800000200100000000000010000000000000000000000200100000000000010000004000000000000400200100000000000000000004000001000800000000000000000020000000004000001000000000200100000000000010000000000000000800000000100080000000000000004002000000000400000100000000000000000000000001000800000000100000000000010000000000001000800000000100080000020000000004000000000000000000000080040000010000000000001000000400000100000040020000000000000000000000000000100000000020000008000002000000000000000100000000020000000000000001000000400000100000040000000000004000000000800000000100000000000010000004000001000000000000000000000000000008004002000000000000000100000000000000008000000001000800000000000000000020010000000000000000800000000100000000000010000004000000000000400000100000000020010000000000000000800000000100000040000000000000002000000000000000100000040020010000000000000000000000000100000000000000000004000001000000000000000080040000000000004000001000000000000100000000020000000000000000000800000000100000000000010008000000001000800000000100000000000000000000000000000000400000000000000020000000004000000000000000000100000000000010000004000000000000400200000000000000010000004000001000000000000000000000020000000000000001000800000200100000000000000000000000000000000400000100000000000000000004000001000000000000100000000000010000004002000000000000200100000000000000000000000000000800000000000000040000010000000000000000800000000100000000000000000004000000000800000000100000000020000000000000001000000000000000000040000010000004000001000000000000000000000000010008000000000000000000000100000000000010000000002000000000000000100000000020010000004000000000800000000000000000020000000000000001000000000000100080000000000000004000000000800400000100000000000000000000000001000000000000000000000020000000000000000000000400000100000000000000008000000001000000000000100000000000000000000000001000000400000100080000000000000000000000000000000000100000000000010000004000000000800000200000000000020000000004000000000000000000100000000000010000000000000000000400000100000000020000000000000001000000000000000000000000000000004000000000800000000100000040000000000000000000000000000000100000040000000000000000001000800000000100000000000000000000000000000800000000000000000020010000004000000000000000000100080000000000000000000001000000000200000000000000010000004000000000000000000100000040000000000004000000000000000000100000000000000008000000000000000000000000000040020010000000000001000000000000000000000020010000000000001000000000000100000000000010000004000000000800000000000080000020000000000000000000000000000100000000020000000004000000000000400000000000040000000000000000000000000000000100000000000000000004000000000000000000000000000000010000000000001000800000000100000000000010000000002000000800000000100000000000000000004000000000000000000100000000020000000000000001000000000000100000000000010000000000000000000000000000000000000000008000000000000800400000100000040000000000000000000000000000000100000000000000000000000000000800400000000000000000010000004000000000000000200000000000000000000004000001000000000000000000000020000000004000000000800000000100000000000000000000002001000000000000100000000000000000000000001000000000000100000000000000000004002001000000000000000000000000000000004000000000000000000100000000020010000000000000000000000200000000040000000000000000000000000000000100000000000010000004000001000000000000000000000020000000000000000000800000000100000000000000000000000000000000000200100000000000010000000000000000000000000000000040000010000000002000000800000000100000000000010008000000000000000000000100000000000000000004000000000000000000000000000000000000004000000000800000000100000000000000000000000001000000400000000000000000010000004000000000000000000100000000020000000000000000000000000000000000000000000000000000001000800000000000080000000000000004000000000000000200100000000000000000000000000000800000000100080000000000000000000001000000000000100000000000000000000000001000000400000000000000020000000000000001000000000000100000000020010000000002000000000000000000000000000000000004000000000800000000000000000000010000004000000000000400000100000000000000000000000000000000000000000000000000000000000000001000000000000100000000020000000000000000000000000000100000000000010000000000000000000000000100000000000000000000000001000000000000100000040020000000000000000000000400000100000000020000000000000000000800000000000080000000000000004000000000000000000000000000000010000000000001000000000000000000000020000000004000000000000000000100000000000000008000000000000000000000100000000000000000004000000000000000000100000000000000000004000000000800000200000000000000010000000000000000000000000000000000000010000000000001000000000000100000000000010000000000000000800000000000000000020000000000000001000800400000000000000000000000000000000000000000200100000000000000000000000001000800000000000000040000000000000000000000000000000100000000000000000004000001000000000000100000000000000000004000000000000000000000000000000000000004000000000000000000000000000020010000000000000000000000000100000040000000008000000000000000000000100000000000000000004000001000000000000100000000000000000000000000000000000000000080000000010000000000000000000000000000000000020000000004000000000800000000000000000000000000000000001000000000000100000000000000000000000000000000400000000000000020010000000000000000000000000100080000020000000000000000000000000000000000000000010000000000001000800000000100000040000000000000000000000000000000000000000020000000000000000000000000000100080000000000000000000001000000000000100000000000000000004000000000000400000000000000000000008004000000000000000000100000000000000000000002000000800000000100000000000000000000000001000000000000000000000020000000000000001000000000000100000000000000000004000000000000000000000000000000010000000000000000800000000000000000000000000000000000000000000000100000000000000000004000000000800000000100000000000010000000000000000000000000000000000000000000000000000000000000200100000000000010000000000000000000000200000000000000010000004000000000000000000100000000000000000000000000000000000000000000000020000000004000000000000000000000000000000000000004002001000000000000100000000000000000000000000000000000000100000040000000000000000000000800000000000000000000010008000000000000000400000000000000020000000000000001000000000000100000000000000000000000000000000000000100000000020010000000000000000000000000100000000020000000000000000000000000000100000000000000000000000000000000400000000000000000000000000000000000000000000000000000000010000004000001000000000000000000000000010000000000000000800000000000000000000000000004000001000000000000000000000000010000000000000000000000000100000000000000000000000001000000000000100000000000000000004000000000000000000000000040000000000004000000000800000000000000000000000000000002000000000000200100000000000000000004000000000000000000100000000000000000000000000,
    0x7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff⟩,
  256,2658,1,4,41,24000,
  0x40020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

end SunPack
end

-- SunMaskCheck
section
namespace SunPack

def tiles (F n : Nat) (place : Nat → Nat) : Nat → Nat → Nat
  | 0, x => if 0 < x ∧ x < n ∧ F%x=0 then 1 <<< (13*place x) else 0
  | e+1, x => tiles F n place e x ||| tiles F n place e (x+2^e)

def laneOnes (n : Nat) := ((1 <<< (13*n))-1)/8191

def maskCheck (p : Plan) : Bool :=
  decide (p.d.n ≤ 4096) &&
  p.d.forward == tiles p.d.F p.d.n id 12 0 &&
  p.d.reverse == tiles p.d.F p.d.n (fun x => p.d.n-x) 12 0 &&
  p.d.padding == 4095*laneOnes (2*p.d.n) &&
  p.mask == (laneOnes (p.U+1) ^^^ laneOnes p.L)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem test23 : maskCheck plan23 = true := by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem test32 : maskCheck plan32 = true := by decide +kernel

end SunPack
end

-- SunPack
section
namespace SunPack
open Finset

set_option maxHeartbeats 1000000 in
def pack (n : ℕ) (f : ℕ → ℕ) : ℕ :=
  ∑ i ∈ range n, f i * 8192^i

set_option maxHeartbeats 1000000 in
theorem unpack (n : ℕ) (f : ℕ → ℕ) :
    pack (n+1) f = f 0 + 8192 * pack n (fun i => f (i+1)) := by
  unfold pack
  rw [sum_range_succ',Nat.pow_zero,Nat.mul_one,Nat.add_comm,mul_sum]
  congr 1
  apply sum_congr rfl
  intro x hx
  rw [Nat.pow_succ]
  ring

set_option maxHeartbeats 1000000 in
theorem test {n i k : ℕ} {f : ℕ → ℕ} (small : ∀ j, f j < 8192)
    (hk : k < 13) :
    (pack n f).testBit (13*i+k) =
      (decide (i < n) && (f i).testBit k) := by
  induction n generalizing i f with
  | zero => simp [pack]
  | succ n ih =>
    rw [unpack]
    cases i with
    | zero =>
      have q : (f 0 + 8192*pack n (fun i => f (i+1))) % (2^13) = f 0 := by
        rw [show 2^13 = (8192 : ℕ) by decide, Nat.add_mul_mod_self_left]
        exact Nat.mod_eq_of_lt (small 0)
      have e := Nat.testBit_mod_two_pow (f 0 + 8192*pack n (fun i => f (i+1))) 13 k
      rw [q] at e
      simpa [hk] using e.symm
    | succ i =>
      rw [show 13*(i+1)+k = 13*i+k+13 by omega,Nat.testBit_add]
      rw [show 2^13 = (8192 : ℕ) by decide,Nat.add_mul_div_left _ _ (by decide),
          Nat.div_eq_of_lt (small 0), Nat.zero_add]
      simpa only [Nat.succ_lt_succ_iff] using
        ih (i := i) (f := fun i => f (i+1)) (fun j => small (j+1))

set_option maxHeartbeats 1000000 in
def contrib (n : ℕ) (f g : ℕ → ℕ) (i x : ℕ) : ℕ :=
  if x ≤ i ∧ i < x+n then f x * g (i-x) else 0

set_option maxHeartbeats 1000000 in
def coeff (n : ℕ) (f g : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ x ∈ range n, contrib n f g i x

set_option maxHeartbeats 1000000 in
private theorem prodRow {n x : ℕ} {f g : ℕ → ℕ} (hx : x < n) :
    ∑ y ∈ range n, (f x * 8192^x) * (g y * 8192^y) =
    ∑ i ∈ range (2*n), contrib n f g i x * 8192^i := by
  let s := (range (2*n)).filter (fun i => x ≤ i ∧ i < x+n)
  calc
    _ = ∑ i ∈ s, (f x*g (i-x)) * 8192^i := by
      refine sum_bij (fun y _ => x+y) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [s,mem_filter,mem_range] at *
        omega
      · intro a _ b _ eq
        omega
      · intro i hi
        simp only [s,mem_filter,mem_range] at hi
        exact ⟨i-x,mem_range.mpr (by omega),by omega⟩
      · intro y _
        rw [Nat.add_sub_cancel_left,pow_add]
        ring
    _ = _ := by
      unfold s contrib
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      split <;> simp

set_option maxHeartbeats 1000000 in
theorem multiply {n : ℕ} {f g : ℕ → ℕ} :
    pack n f * pack n g = pack (2*n) (coeff n f g) := by
  unfold pack coeff
  rw [sum_mul_sum]
  simp_rw [sum_mul]
  rw [sum_comm (s := range (2*n))]
  exact sum_congr rfl (fun _ hx => prodRow (mem_range.mp hx))

set_option maxHeartbeats 1000000 in
private theorem coeffBound {n i : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1) :
    coeff n f g i ≤ n := by
  have h : ∀ x ∈ range n, contrib n f g i x ≤ 1 := by
    intro x _
    unfold contrib
    split
    · simpa only [Nat.one_mul] using Nat.mul_le_mul (hf x) (hg (i-x))
    · exact Nat.zero_le _
  simpa [coeff] using sum_le_sum h

set_option maxHeartbeats 1000000 in
def bias (n : ℕ) : ℕ := pack (2*n) (fun _ => 4095)

set_option maxHeartbeats 1000000 in
theorem hit {n i : ℕ} {f g : ℕ → ℕ}
    (len : n ≤ 4096) (hf : ∀ x, f x ≤ 1) (hg : ∀ x, g x ≤ 1)
    (yes : (pack n f * pack n g + bias n).testBit (13*i+12) = true) :
    ∃ x y, x < n ∧ y < n ∧ f x = 1 ∧ g y = 1 ∧ x+y=i := by
  have eq : pack n f * pack n g + bias n =
      pack (2*n) (fun i => coeff n f g i + 4095) := by
    rw [multiply]
    unfold pack bias
    simp only [pack,add_mul,sum_add_distrib]
  have bounded : ∀ j, coeff n f g j + 4095 < 8192 := by
    intro j
    have h := coeffBound (n := n) (i := j) hf hg
    omega
  rw [eq,test bounded (by decide : 12 < 13),Bool.and_eq_true] at yes
  by_contra bad
  have no : coeff n f g i = 0 := by
    apply sum_eq_zero
    intro x hx
    unfold contrib
    split
    · rename_i hi
      by_cases e : f x = 0
      · simp [e]
      have ez : g (i-x) = 0 := by
        by_contra h
        have a := hf x
        have b := hg (i-x)
        exact bad ⟨x,i-x,mem_range.mp hx,by omega,by omega,by omega,by omega⟩
      simp [ez]
    · rfl
  have impossible := yes.2
  rw [no] at impossible
  exact (by decide : (0+4095 : ℕ).testBit 12 ≠ true) impossible

end SunPack
end

-- SunSplit
section
namespace SunPack

set_option maxHeartbeats 1000000 in
structure Sound (d : Data) : Prop where
  length : d.n ≤ 4096
  pads : d.padding = bias d.n
  fwd : ∀ i, d.forward.testBit i = true → ∃ x, i=13*x ∧ x<d.n ∧ 0<x ∧ x ∣ d.F
  rev : ∀ i, d.reverse.testBit i = true → ∃ y, i+13*y=13*d.n ∧ 0<y ∧ y ∣ d.F

set_option maxHeartbeats 1000000 in
theorem partSpec {d : Data} (good : Sound d) {t i : ℕ}
    (yes : (parts d t).testBit i = true) :
    ∃ x y, i=13*x ∧ x<d.n ∧ (0<x ∧ x ∣ d.F) ∧ (0<y ∧ y ∣ d.F) ∧ x+y=t := by
  unfold parts at yes
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at yes
  obtain ⟨x,rfl,hx,pos,dvd⟩ := good.fwd _ yes.1
  obtain ⟨y,ey,py,dy⟩ := good.rev _ yes.2.2
  exact ⟨x,y,rfl,hx,⟨pos,dvd⟩,⟨py,dy⟩,by omega⟩

set_option maxHeartbeats 1000000 in
private theorem bitSmall (E i : ℕ) : bit E i ≤ 1 := by
  unfold bit
  split <;> decide

set_option maxHeartbeats 1000000 in
private theorem stored {E n : ℕ}
    (h : ∀ j, E.testBit j = true → ∃ x, j=13*x ∧ x<n) :
    E = pack n (bit E) := by
  apply Nat.eq_of_testBit_eq
  intro j
  have small : ∀ t, bit E t < 8192 := fun t => (bitSmall E t).trans_lt (by decide)
  have he : 13*(j/13)+(j%13) = j := Nat.div_add_mod _ _
  have e := test (n := n) (i := j/13) small (show j%13 < 13 by omega)
  rw [he] at e
  rw [e]
  by_cases z : j%13 = 0
  · have m : 13*(j/13) = j := by omega
    unfold bit
    rw [z,m]
    cases b : E.testBit j
    · simp
    · obtain ⟨x,g,hx⟩ := h _ b
      have u : j/13 < n := by omega
      simp [u]
  · have zero : E.testBit j = false := by
      cases b : E.testBit j with
      | false => rfl
      | true =>
        obtain ⟨x,g,_⟩ := h _ b
        omega
    have lt : bit E (j/13) < 2^(j%13) := by
      apply (bitSmall _ _).trans_lt
      exact Nat.one_lt_two_pow z
    rw [zero,Nat.testBit_lt_two_pow lt,Bool.and_false]

set_option maxHeartbeats 1000000 in
private theorem partPack {d : Data} (good : Sound d) (t : ℕ) :
    parts d t = pack d.n (bit (parts d t)) := by
  apply stored
  intro j h
  obtain ⟨x,_,eq,hx,_⟩ := partSpec good h
  exact ⟨x,eq,hx⟩

set_option maxHeartbeats 1000000 in
theorem reachSound {d : Data} (good : Sound d) {S t A : ℕ}
    (yes : (reach d S t).testBit (13*A) = true) :
    ∃ u x v y, (0<u ∧ u ∣ d.F) ∧ (0<x ∧ x ∣ d.F) ∧
      (0<v ∧ v ∣ d.F) ∧ (0<y ∧ y ∣ d.F) ∧
      u+x=A ∧ x+y=t ∧ u+x+v+y=S := by
  unfold reach at yes
  rw [Nat.testBit_shiftRight,Nat.add_comm 12,good.pads,
    partPack good t,partPack good (S-t)] at yes
  obtain ⟨a,b,_,_,ea,eb,es⟩ := hit good.length (bitSmall _) (bitSmall _) yes
  simp only [bit] at ea eb
  have ha : (parts d t).testBit (13*a) = true := by
    by_contra bad
    simp [bad] at ea
  have hb : (parts d (S-t)).testBit (13*b) = true := by
    by_contra bad
    simp [bad] at eb
  obtain ⟨x,y,ex,_,hx,hy,et⟩ := partSpec good ha
  obtain ⟨u,v,eu,_,hu,hv,ec⟩ := partSpec good hb
  exact ⟨u,x,v,y,hu,hx,hv,hy,by omega,et,by omega⟩

end SunPack
end

-- SunLanes
section
namespace SunPack

set_option maxHeartbeats 1000000 in
def Solves (F S t D a : ℕ) : Prop :=
  ∃ u x v y : ℕ, (0<u ∧ u ∣ F) ∧ (0<x ∧ x ∣ F) ∧ (0<v ∧ v ∣ F) ∧
    (0<y ∧ y ∣ F) ∧ u+x+v+y=S ∧ D*(v+y)+x+y+D*a=D*S+t

set_option maxHeartbeats 1000000 in
theorem reflect {F S t D a b : ℕ} (sum : a+b=S) (ht : t ≤ S)
    (sol : Solves F S (S-t) D b) : Solves F S t D a := by
  obtain ⟨u,x,v,y,hu,hx,hv,hy,me,mo⟩ := sol
  refine ⟨y,v,x,u,hy,hv,hx,hu,by omega,?_⟩
  have h1 := congrArg (fun z => D*z) sum
  have h2 := congrArg (fun z => D*z) me
  have h3 : S-t+t=S := Nat.sub_add_cancel ht
  linarith only [me,mo,h1,h2,h3]

set_option maxHeartbeats 1000000 in
private theorem basic {d : Data} {S t D a : ℕ} (good : Sound d)
    (h : (reach d S t).testBit (13*a) = true) : Solves d.F S t D a := by
  obtain ⟨u,x,v,y,hu,hx,hv,hy,e1,e2,e3⟩ := reachSound good h
  refine ⟨u,x,v,y,hu,hx,hv,hy,e3,?_⟩
  rw [← e1,← e2,← e3]
  ring

set_option maxHeartbeats 1000000 in
theorem shiftedSound {d : Data} {S t D j a : ℕ} (good : Sound d)
    (h : (shifted d S t D j).testBit (13*a) = true) : Solves d.F S t D a := by
  unfold shifted at h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨ha,h⟩
  · rw [← Nat.mul_add] at h
    obtain ⟨u,x,v,y,hu,hx,hv,hy,e1,e2,e3⟩ := reachSound good h
    refine ⟨u,x,v,y,hu,hx,hv,hy,e3,?_⟩
    have e := congrArg (fun z => D*z) e1
    rw [← e3]
    linarith only [e,e2]
  · rw [← Nat.mul_sub] at h
    obtain ⟨u,x,v,y,hu,hx,hv,hy,e1,e2,e3⟩ := reachSound good h
    refine ⟨u,x,v,y,hu,hx,hv,hy,e3,?_⟩
    have e := congrArg (fun z => D*z) (show u+x+j=a by omega)
    have e' : x+y+j*D=t := by omega
    rw [← e3]
    linarith only [e,e']

set_option maxHeartbeats 1000000 in
private theorem missed {ask got i : ℕ} (on : ask.testBit i = true) :
    got.testBit i = true ∨ (missing ask got).testBit i = true := by
  unfold missing
  rw [Nat.testBit_xor,Nat.testBit_and,on]
  cases got.testBit i <;> decide

set_option maxHeartbeats 1000000 in
private theorem nonempty {ask i : ℕ} (on : ask.testBit i = true) :
    (ask == 0) = false := by
  by_cases eqn : ask=0
  · simp [eqn] at on
  · simp [eqn]

set_option maxHeartbeats 1000000 in
theorem adjustSound {d : Data} {S t D J n ask a : ℕ} (good : Sound d)
    (on : ask.testBit (13*a) = true)
    (yes : adjust d S t D J n ask = true) : Solves d.F S t D a := by
  induction n generalizing ask with
  | zero => rw [adjust,nonempty on] at yes; contradiction
  | succ n ih =>
    rcases missed (got := shifted d S t D (J-n)) on with hit | remains
    · exact shiftedSound good hit
    · rw [adjust] at yes
      simp only [nonempty remains,Bool.false_or] at yes
      exact ih remains yes

set_option maxHeartbeats 1000000 in
theorem distanceSound {d : Data} {S t D J lo hi ask a : ℕ} (good : Sound d)
    (on : ask.testBit (13*a) = true) (pos : 0 < D) (low : lo ≤ D) (high : D ≤ hi)
    (yes : byDistance d S t J lo ask hi = true) : Solves d.F S t D a := by
  induction hi with
  | zero => omega
  | succ n ih =>
    have h : ¬ n+1 < lo := by omega
    simp only [byDistance,h,decide_false,Bool.false_or,Bool.and_eq_true] at yes
    rcases Nat.eq_or_lt_of_le high with e | e
    · subst D
      exact adjustSound good on yes.1
    · exact ih (by omega) yes.2

set_option maxHeartbeats 1000000 in
theorem heightSound {d : Data} {S D J lo hi ask a h n : ℕ} (good : Sound d)
    (on : ask.testBit (13*a) = true) (pos : 0 < D) (low : lo ≤ D) (high : D ≤ hi)
    (wide : 2*h ≤ D) (included : h < n)
    (yes : byHeight d S J lo hi ask n = true) : Solves d.F S (S/2-h) D a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [byHeight] at yes
    obtain ⟨head,tail⟩ := Bool.and_eq_true _ _ |>.mp yes
    by_cases e : h=n
    · subst h
      rcases missed (got := reach d S (S/2-n)) on with hit | remain
      · exact basic good hit
      · simp only [nonempty remain,Bool.false_or] at head
        exact distanceSound good remain pos (max_le low wide) high head
    · exact ih (by omega) tail

end SunPack
end

-- SunBatches
section
namespace SunPack

def RangeOK (p : Plan) (lo hi : Nat) : Prop :=
  ∀ S : Nat, lo ≤ S → S < hi → row p S = true

theorem ofBatch {p : Plan} {lo n : Nat} (h : batch p lo n = true) :
    RangeOK p lo (lo+n) := by
  intro S h₁ h₂
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    by_cases top : S=lo+n
    · exact top ▸ h.1
    · exact ih h.2 (by omega)

theorem stitch {p : Plan} {a b c : Nat} (l : RangeOK p a b) (r : RangeOK p b c) :
    RangeOK p a c := by
  intro S hs hu
  by_cases h : S < b
  · exact l S hs h
  · exact r S (by omega) hu

end SunPack
end

-- SunPackRange
section
namespace SunPack

set_option maxHeartbeats 1000000 in
structure Good (p : Plan) : Prop where
  data : Sound p.d
  mask : ∀ a : ℕ, p.L ≤ a → a ≤ p.U → p.mask.testBit (13*a) = true

set_option maxHeartbeats 1000000 in
private theorem askOn {p : Plan} (data : Good p) {a S : ℕ}
    (lo : p.L ≤ a) (hi : a ≤ p.U) (other : a+p.L ≤ S) :
    (askAt p S).testBit (13*a) = true := by
  unfold askAt
  rw [Nat.testBit_and,data.mask a lo hi,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one]
  simp only [Bool.true_and,decide_eq_true_eq]
  omega

set_option maxHeartbeats 1000000 in
private theorem radiusOK {p : Plan} {D S : ℕ} (top : D ≤ p.hi)
    (cost : (S-(2*p.L+4))*D ≤ p.budget) : D ≤ radius p S := by
  unfold radius
  split
  · exact top
  · rename_i h
    have pos : 0 < S-(2*p.L+4) := by omega
    refine le_min top ((Nat.le_div_iff_mul_le pos).2 ?_)
    exact (Nat.mul_comm _ _).le.trans cost

set_option maxHeartbeats 1000000 in
private theorem halfRow {p : Plan} {D a b S t : ℕ}
    (good : Good p) (ok : row p S = true)
    (top : D ≤ radius p S) (low : p.lo ≤ D) (pos : 0 < D)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (sum : a+b=S)
    (ht : t ≤ S/2) (near : 2*(S/2-t) ≤ D) : Solves p.d.F S t D a := by
  have on := askOn good alo ahi (S := S) (by omega)
  have got := heightSound good.data on pos low top near (by omega : S/2-t < radius p S / 2 + 1) ok
  rwa [show S/2-(S/2-t)=t by omega] at got

set_option maxHeartbeats 1000000 in
theorem rowSound {p : Plan} {D a b S t : ℕ}
    (good : Good p) (ok : row p S = true)
    (low : p.lo ≤ D) (top : D ≤ p.hi) (pos : 0 < D)
    (cost : (S-(2*p.L+4))*D ≤ p.budget)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (bhi : b ≤ p.U)
    (sum : a+b=S) (ht : t ≤ S) (near : 2*(S/2-t) ≤ D) (near' : 2*(t-S/2) ≤ D) :
    Solves p.d.F S t D a := by
  have upper := radiusOK top cost
  by_cases below : t ≤ S/2
  · exact halfRow good ok upper low pos alo ahi blo sum below near
  · apply reflect sum ht
    exact halfRow good ok upper low pos blo bhi alo (by omega) (by omega) (by omega)

set_option maxHeartbeats 1000000 in
theorem split {p : Plan} (good : Good p)
    (checked : RangeOK p (2*p.L) (p.L+p.U+2))
    {D a b : ℕ} (pos : 0 < D) (low : p.lo ≤ D) (top : D ≤ p.hi)
    (wide : D ≤ 2*p.L)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (bhi : b ≤ p.U)
    (size : a+b ≤ p.L+p.U+1) (cost : (a+b-(2*p.L+4))*D ≤ p.budget)
    (h : ℤ) (hn : -(D : ℤ) ≤ 2*h) (hp : 2*h ≤ D) :
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ p.d.F) ∧ (0 < x ∧ x ∣ p.d.F) ∧
      (0 < v ∧ v ∣ p.d.F) ∧ (0 < y ∧ y ∣ p.d.F) ∧ u+x+v+y = a+b ∧
      ((D*(v+y)+x+y : ℕ) : ℤ) = ((D*b+(a+b)/2 : ℕ) : ℤ)+h := by
  let t := (((a+b)/2 : ℕ) + h).toNat
  have ok := checked (a+b) (by omega) (by omega)
  obtain ⟨u,x,v,y,hu,hx,hv,hy,hm,he⟩ :=
    rowSound (a := a) (b := b) (t := t) good ok low top pos cost alo ahi blo bhi
      rfl (by unfold t; omega) (by unfold t; omega) (by unfold t; omega)
  refine ⟨u,x,v,y,hu,hx,hv,hy,hm,?_⟩
  rw [Nat.mul_add D a b] at he
  unfold t at he
  omega

end SunPack
end

-- SunGood
section
namespace SunPack

set_option maxHeartbeats 1000000 in
private theorem tileSound {F n e start i : ℕ} {place : ℕ → ℕ}
    (yes : (tiles F n place e start).testBit i = true) :
    ∃ x, 0 < x ∧ x < n ∧ x ∣ F ∧ i=13*place x := by
  induction e generalizing start with
  | zero =>
    rw [tiles] at yes
    split at yes
    · rename_i h
      rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at yes
      exact ⟨start,h.1,h.2.1,Nat.dvd_of_mod_eq_zero h.2.2,yes.symm⟩
    · simp at yes
  | succ e ih =>
    rw [tiles,Nat.testBit_or,Bool.or_eq_true] at yes
    exact yes.elim (fun h => ih h) (fun h => ih h)

set_option maxHeartbeats 1000000 in
theorem laneOnes_eq (n : ℕ) : laneOnes n = pack n (fun _ => 1) := by
  have e : 8191 * pack n (fun _ => 1) + 1 = 8192^n := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [unpack,pow_succ,← ih]
      ring
  unfold laneOnes
  rw [Nat.shiftLeft_eq,Nat.one_mul,pow_mul,show 2^13=(8192 : ℕ) by decide,← e,
    Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

set_option maxHeartbeats 1000000 in
private theorem selectLane (n i : ℕ) :
    (laneOnes n).testBit (13*i) = decide (i<n) := by
  have h := test (n := n) (i := i) (f := fun _ => 1)
    (fun _ => by decide) (show 0 < 13 by decide)
  rw [laneOnes_eq]
  simpa using h

set_option maxHeartbeats 1000000 in
theorem ofMaskCheck {p : Plan} (yes : maskCheck p = true) : Good p := by
  unfold maskCheck at yes
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at yes
  obtain ⟨⟨⟨⟨len,forward⟩,reverse⟩,pad⟩,mask⟩ := yes
  refine ⟨⟨len,?_,?_,?_⟩,?_⟩
  · rw [pad,laneOnes_eq]
    unfold bias pack
    rw [Finset.mul_sum]
    simp only [one_mul]
  · intro i h
    rw [forward] at h
    obtain ⟨x,hx,hn,hd,he⟩ := tileSound h
    exact ⟨x,he,hn,hx,hd⟩
  · intro i h
    rw [reverse] at h
    obtain ⟨y,hy,hn,hd,he⟩ := tileSound h
    exact ⟨y,by omega,hy,hd⟩
  · intro a lo hi
    rw [mask,Nat.testBit_xor,selectLane,selectLane]
    simp [show a < p.U+1 by omega,show ¬a<p.L by omega]

set_option maxHeartbeats 1000000 in
theorem good23 : Good plan23 := ofMaskCheck test23
set_option maxHeartbeats 1000000 in
theorem good32 : Good plan32 := ofMaskCheck test32

end SunPack
end

-- SunTerminal
section
namespace SunTerminal
open SunPack SunFour

set_option maxHeartbeats 1000000 in
def forLength (k : ℕ) : Plan := if k ≤ 32 then plan23 else plan32

set_option maxHeartbeats 1000000 in
def cutoff (k D₀ : ℕ) : ℕ :=
  let z := forLength k
  (z.U-z.L-2)*D₀/(k-1)

set_option maxHeartbeats 1000000 in
def terminal (k p D D₀ : ℕ) : Endgame :=
  let z := forLength k
  baseline z.d.F (k-1) p D z.L z.U (cutoff k D₀)

set_option maxHeartbeats 1000000 in
structure Space (k p D D₀ : ℕ) : Prop where
  bottom : 23 ≤ k
  top : k ≤ 49
  room : p+D+1 ≤ k-1
  start : (forLength k).lo ≤ D₀
  ordered : D₀ ≤ D
  bound : D₀ ≤ 10
  limit : D ≤ (forLength k).hi

end SunTerminal
end

-- SunBalance
section
namespace SunAffine

set_option maxHeartbeats 1000000 in
structure Site where
  i : ℕ
  F : ℕ
  lo : ℚ
  hi : ℚ

set_option maxHeartbeats 1000000 in
structure Step where
  x : Site
  y : Site
  L : ℚ
  U : ℚ
  ρ : ℚ
  a : ℚ
  b : ℚ

set_option maxHeartbeats 1000000 in
def InRange (s : Site) (z : ℚ) : Prop := s.lo ≤ z ∧ z ≤ s.hi

set_option maxHeartbeats 1000000 in
def left (m : Step) (s : Site) : ℚ := max (m.L - s.i) 0

set_option maxHeartbeats 1000000 in
def right (m : Step) (s : Site) : ℚ := max ((s.i : ℚ) - m.U) 0

set_option maxHeartbeats 1000000 in
def shortfall (m : Step) (z : ℚ) : ℚ := m.a*z + m.b

set_option maxHeartbeats 1000000 in
def lowCost (m : Step) (z w : ℚ) : ℚ :=
  left m m.x * shortfall m z + left m m.y * shortfall m w

set_option maxHeartbeats 1000000 in
def highCost (m : Step) (z w : ℚ) : ℚ :=
  right m m.x * shortfall m z + right m m.y * shortfall m w

set_option maxHeartbeats 1000000 in
structure Ideal (m : Step) (R B H z w : ℚ) : Prop where
  zfit : InRange m.x z
  wfit : InRange m.y w
  mass : z+w = R+2-m.ρ
  moment : m.x.i*z + m.y.i*w = B+m.x.i+m.y.i-H

set_option maxHeartbeats 1000000 in
theorem mixWeights {l u : ℚ} (hl : 0 ≤ l) (hu : 0 ≤ u) :
    ∃ r s : ℚ, 0 ≤ r ∧ 0 ≤ s ∧ r+s=1 ∧ r*l=s*u := by
  by_cases h : l+u = 0
  · exact ⟨1,0,by decide,le_rfl,by ring,by linarith only [hl,hu,h]⟩
  have d : 0 < l+u := lt_of_le_of_ne (add_nonneg hl hu) (Ne.symm h)
  refine ⟨u/(l+u),l/(l+u),div_nonneg hu d.le,div_nonneg hl d.le,?_,?_⟩
  · rw [← add_div, add_comm u, div_self h]
  · field_simp

set_option maxHeartbeats 1000000 in
theorem within {r s z w : ℚ} {i : Site} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (h : r+s = 1) (hz : InRange i z) (hw : InRange i w) :
    InRange i (r*z+s*w) := by
  constructor
  · have t := congrArg (fun c => c*i.lo) h
    linarith only [t,mul_le_mul_of_nonneg_left hz.1 hr,mul_le_mul_of_nonneg_left hw.1 hs]
  · have t := congrArg (fun c => c*i.hi) h
    linarith only [t,mul_le_mul_of_nonneg_left hz.2 hr,mul_le_mul_of_nonneg_left hw.2 hs]

set_option maxHeartbeats 1000000 in
private theorem blend {R B H J z w u v r s : ℚ} {m : Step}
    (hl : Ideal m R B H z w) (hu : Ideal m R B J u v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r+s=1) :
    Ideal m R B (r*H+s*J) (r*z+s*u) (r*w+s*v) := by
  refine ⟨within hr hs h hl.zfit hu.zfit,within hr hs h hl.wfit hu.wfit,?_,?_⟩
  · calc
      _ = r*(z+w)+s*(u+v) := by ring
      _ = (r+s)*(R+2-m.ρ) := by rw [hl.mass,hu.mass]; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = r*(m.x.i*z + m.y.i*w)+s*(m.x.i*u + m.y.i*v) := by ring
      _ = (r+s)*(B+m.x.i+m.y.i)-(r*H+s*J) := by rw [hl.moment,hu.moment]; ring
      _ = _ := by rw [h,one_mul]

set_option maxHeartbeats 1000000 in
private theorem mixCost (m : Step) {r s : ℚ} (z w u v : ℚ) (h : r+s=1) :
    lowCost m (r*z+s*u) (r*w+s*v) =
      r*lowCost m z w + s*lowCost m u v := by
  have e : ∀ z u, shortfall m (r*z+s*u) = r*shortfall m z+s*shortfall m u := by
    intro z u
    unfold shortfall
    calc
      _ = m.a*(r*z+s*u)+(r+s)*m.b := by rw [h,one_mul]
      _ = _ := by ring
  unfold lowCost
  rw [e z u,e w v]
  ring

set_option maxHeartbeats 1000000 in
theorem balance {R B : ℚ} {m : Step}
    (low : ∃ z w, Ideal m R B (m.L*m.ρ) z w)
    (high : ∃ z w, Ideal m R B (m.U*m.ρ) z w)
    (guard : ∀ H z w, Ideal m R B H z w →
      0 ≤ lowCost m z w ∧ 0 ≤ highCost m z w ∧
      lowCost m z w + highCost m z w ≤ (m.U-m.L)*m.ρ) :
    ∃ H z w, Ideal m R B H z w ∧
      lowCost m z w ≤ H-m.L*m.ρ ∧ highCost m z w ≤ m.U*m.ρ-H := by
  obtain ⟨z,w,hl⟩ := low
  obtain ⟨u,v,hu⟩ := high
  obtain ⟨l,_,_⟩ := guard _ _ _ hl
  obtain ⟨_,e,f⟩ := guard _ _ _ hu
  obtain ⟨r,s,hr,hs,h,hcost⟩ := mixWeights l
    (show 0 ≤ (m.U-m.L)*m.ρ-lowCost m u v by linarith only [e,f])
  have sol := blend hl hu hr hs h
  have eqn : lowCost m (r*z+s*u) (r*w+s*v) = r*(m.L*m.ρ)+s*(m.U*m.ρ)-m.L*m.ρ := by
    rw [mixCost m z w u v h]
    have one : (r+s)*(m.L*m.ρ) = m.L*m.ρ := by rw [h,one_mul]
    linarith only [hcost,one]
  obtain ⟨_,_,hgu⟩ := guard _ _ _ sol
  exact ⟨_,_,_,sol,eqn.le,by linarith only [eqn,hgu]⟩

set_option maxHeartbeats 1000000 in
structure Limits (m : Step) (A E d : ℚ) : Prop where
  lx : 0 ≤ m.x.lo
  ly : 0 ≤ m.y.lo
  slope : 0 ≤ m.a
  intercept : 0 ≤ m.b
  dist : 0 ≤ d
  dx : left m m.x + right m m.x ≤ d
  dy : left m m.y + right m m.y ≤ d
  err : m.a*(A+2-m.ρ)+2*m.b ≤ E
  fits : d*E ≤ (m.U-m.L)*m.ρ

set_option maxHeartbeats 1000000 in
private theorem shortBound {R B H z w A E d : ℚ} {m : Step}
    (lim : Limits m A E d) (hR : R ≤ A) (h : Ideal m R B H z w) :
    shortfall m z + shortfall m w ≤ E := by
  have r := mul_le_mul_of_nonneg_left hR lim.slope
  have eqn : m.a*(z+w) = m.a*(R+2-m.ρ) := by rw [h.mass]
  unfold shortfall
  linarith only [r,lim.err,eqn]

set_option maxHeartbeats 1000000 in
theorem budget {R B A E d : ℚ} {m : Step}
    (lim : Limits m A E d) (hR : R ≤ A) :
    ∀ H z w, Ideal m R B H z w →
      0 ≤ lowCost m z w ∧ 0 ≤ highCost m z w ∧
      lowCost m z w + highCost m z w ≤ (m.U-m.L)*m.ρ := by
  intro H z w h
  have hz : 0 ≤ shortfall m z :=
    add_nonneg (mul_nonneg lim.slope (lim.lx.trans h.zfit.1)) lim.intercept
  have hw : 0 ≤ shortfall m w :=
    add_nonneg (mul_nonneg lim.slope (lim.ly.trans h.wfit.1)) lim.intercept
  have x := mul_le_mul_of_nonneg_right lim.dx hz
  have y := mul_le_mul_of_nonneg_right lim.dy hw
  have sum := mul_le_mul_of_nonneg_left (shortBound lim hR h) lim.dist
  unfold lowCost highCost
  refine ⟨?_,?_,?_⟩
  · exact add_nonneg (mul_nonneg (le_max_right _ _) hz) (mul_nonneg (le_max_right _ _) hw)
  · exact add_nonneg (mul_nonneg (le_max_right _ _) hz) (mul_nonneg (le_max_right _ _) hw)
  · linarith only [x,y,sum,lim.fits]

set_option maxHeartbeats 1000000 in
def Net (m : Step) (s : Site) : Prop :=
  ∀ z, InRange s z → ∃ x : ℕ, 0 < x ∧ x ∣ s.F ∧ (x : ℚ) ≤ z ∧ z-x ≤ shortfall m z

set_option maxHeartbeats 1000000 in
private theorem charge {e t c : ℚ} (he : 0 ≤ e) (ht : e ≤ t) :
    c*e ≤ max c 0*t :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) he).trans
    (mul_le_mul_of_nonneg_left ht (le_max_right _ _))

set_option maxHeartbeats 1000000 in
def remMass (R : ℚ) (x y : ℕ) : ℚ := R+2-x-y

set_option maxHeartbeats 1000000 in
def remMoment (m : Step) (B : ℚ) (x y : ℕ) : ℚ :=
  B+m.x.i+m.y.i-m.x.i*(x : ℚ)-m.y.i*(y : ℚ)

set_option maxHeartbeats 1000000 in
theorem roundPair {R B A E d : ℚ} {m : Step}
    (lim : Limits m A E d) (hR : R ≤ A)
    (low : ∃ z w, Ideal m R B (m.L*m.ρ) z w)
    (high : ∃ z w, Ideal m R B (m.U*m.ρ) z w)
    (nx : Net m m.x) (ny : Net m m.y) :
    ∃ x y : ℕ, (0 < x ∧ x ∣ m.x.F) ∧ (0 < y ∧ y ∣ m.y.F) ∧
      m.ρ ≤ remMass R x y ∧ remMass R x y ≤ m.ρ+E ∧
      m.L * remMass R x y ≤ remMoment m B x y ∧
      remMoment m B x y ≤ m.U * remMass R x y := by
  obtain ⟨H,z,w,sol,lowOK,highOK⟩ := balance low high (budget lim hR)
  obtain ⟨x,px,dx,ex,tx⟩ := nx _ sol.zfit
  obtain ⟨y,py,dy,ey,ty⟩ := ny _ sol.wfit
  have fm : remMass R x y = m.ρ+(z-x)+(w-y) := by
    unfold remMass
    linarith only [sol.mass]
  have fz : remMoment m B x y = H+m.x.i*(z-x)+m.y.i*(w-y) := by
    unfold remMoment
    linarith only [sol.moment]
  refine ⟨x,y,⟨px,dx⟩,⟨py,dy⟩,?_,?_,?_,?_⟩
  · linarith only [fm,ex,ey]
  · linarith only [fm,tx,ty,shortBound lim hR sol]
  · rw [fm,fz]
    have xcost := charge (c := m.L-m.x.i) (sub_nonneg.mpr ex) tx
    have ycost := charge (c := m.L-m.y.i) (sub_nonneg.mpr ey) ty
    unfold lowCost left at lowOK
    linarith only [xcost,ycost,lowOK]
  · rw [fm,fz]
    have xcost := charge (c := (m.x.i : ℚ)-m.U) (sub_nonneg.mpr ex) tx
    have ycost := charge (c := (m.y.i : ℚ)-m.U) (sub_nonneg.mpr ey) ty
    unfold highCost right at highOK
    linarith only [xcost,ycost,highOK]

end SunAffine
end

-- SunCorners
section
namespace SunAffine

set_option maxHeartbeats 1000000 in
structure Region where
  minMass : ℚ
  cap : ℕ
  low : ℚ
  high : ℚ

set_option maxHeartbeats 1000000 in
def Inside (f : Region) (R B : ℕ) : Prop :=
  f.minMass ≤ R ∧ R ≤ f.cap ∧ f.low*R ≤ B ∧ (B : ℚ) ≤ f.high*R

set_option maxHeartbeats 1000000 in
def Corners (f : Region) (m : Step) (H : ℚ) : Prop :=
  (∃ z w, Ideal m f.minMass (f.low*f.minMass) H z w) ∧
  (∃ z w, Ideal m f.cap (f.low*f.cap) H z w) ∧
  (∃ z w, Ideal m f.minMass (f.high*f.minMass) H z w) ∧
  (∃ z w, Ideal m f.cap (f.high*f.cap) H z w)

set_option maxHeartbeats 1000000 in
private theorem span {m : Step} {X Y t H p q a b : ℚ}
    (hx : X ≤ t) (hy : t ≤ Y)
    (A : ∃ z w, Ideal m (p*X+q) (a*X+b) H z w)
    (B : ∃ z w, Ideal m (p*Y+q) (a*Y+b) H z w) :
    ∃ z w, Ideal m (p*t+q) (a*t+b) H z w := by
  obtain ⟨z,w,hl⟩ := A
  obtain ⟨u,v,hu⟩ := B
  obtain ⟨r,s,hr,hs,h,he⟩ := mixWeights (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  have dist : r*X+s*Y = t := by
    have e : (r+s)*t = t := by rw [h,one_mul]
    linarith only [e,he]
  refine ⟨_,_,within hr hs h hl.zfit hu.zfit,within hr hs h hl.wfit hu.wfit,?_,?_⟩
  · calc
      _ = r*(z+w)+s*(u+v) := by ring
      _ = p*(r*X+s*Y)+(r+s)*(q+2-m.ρ) := by rw [hl.mass,hu.mass]; ring
      _ = _ := by rw [dist,h]; ring
  · calc
      _ = r*(m.x.i*z + m.y.i*w)+s*(m.x.i*u + m.y.i*v) := by ring
      _ = a*(r*X+s*Y)+(r+s)*(b+m.x.i+m.y.i-H) := by rw [hl.moment,hu.moment]; ring
      _ = _ := by rw [dist,h]; ring

set_option maxHeartbeats 1000000 in
theorem targets {f : Region} {m : Step} {H : ℚ} {R B : ℕ}
    (c : Corners f m H) (s : Inside f R B) :
    ∃ z w, Ideal m R B H z w := by
  have line : ∀ t : ℚ, (∃ z w, Ideal m f.minMass (t*f.minMass) H z w) →
      (∃ z w, Ideal m f.cap (t*f.cap) H z w) → ∃ z w, Ideal m R (t*R) H z w := by
    intro t u v
    have hi : (R : ℚ) ≤ f.cap := by exact_mod_cast s.2.1
    simpa only [one_mul,add_zero] using
      span (m := m) (p := 1) (q := 0) (a := t) (b := 0) (H := H) s.1 hi
        (by simpa only [one_mul,add_zero] using u) (by simpa only [one_mul,add_zero] using v)
  obtain ⟨a,b,c,d⟩ := c
  simpa only [zero_mul,zero_add,one_mul,add_zero] using
    span (m := m) (p := 0) (q := R) (a := 1) (b := 0) (H := H) s.2.2.1 s.2.2.2
      (by simpa only [zero_mul,zero_add,one_mul,add_zero] using line f.low a b)
      (by simpa only [zero_mul,zero_add,one_mul,add_zero] using line f.high c d)

end SunAffine
end

-- SunMove
section
namespace SunAffine

set_option maxHeartbeats 1000000 in
structure Move where
  step : Step
  E : ℚ
  d : ℚ
  nextMin : ℚ
  nextCap : ℕ

set_option maxHeartbeats 1000000 in
def Move.dest (t : Move) : Region :=
  ⟨t.nextMin,t.nextCap,t.step.L,t.step.U⟩

set_option maxHeartbeats 1000000 in
structure Legal (f : Region) (t : Move) : Prop where
  limits : Limits t.step f.cap t.E t.d
  low : Corners f t.step (t.step.L*t.step.ρ)
  high : Corners f t.step (t.step.U*t.step.ρ)
  nx : Net t.step t.step.x
  ny : Net t.step t.step.y
  positive : 0 ≤ t.step.ρ
  moment : 0 ≤ t.step.L
  under : t.nextMin ≤ t.step.ρ
  over : t.step.ρ+t.E < t.nextCap+1

set_option maxHeartbeats 1000000 in
private theorem residual {X Y : ℕ} {z : ℚ} (he : (X : ℚ)-Y=z) (hz : 0 ≤ z) :
    ∃ b : ℕ, X=Y+b ∧ (b : ℚ)=z := by
  have u : (Y : ℚ) ≤ X := by linarith only [he,hz]
  have v : Y ≤ X := by exact_mod_cast u
  refine ⟨X-Y,by omega,?_⟩
  rw [Nat.cast_sub v,he]

set_option maxHeartbeats 1000000 in
theorem advance {f : Region} {t : Move} {R B : ℕ}
    (h : Legal f t) (s : Inside f R B) :
    ∃ x y r b : ℕ, (0 < x ∧ x ∣ t.step.x.F) ∧ (0 < y ∧ y ∣ t.step.y.F) ∧
      R+2=x+y+r ∧ B+t.step.x.i+t.step.y.i=t.step.x.i*x+t.step.y.i*y+b ∧
      Inside t.dest r b := by
  have hR : (R : ℚ) ≤ f.cap := by exact_mod_cast s.2.1
  obtain ⟨x,y,dx,dy,lo,hi,lower,upper⟩ :=
    roundPair h.limits hR (targets h.low s) (targets h.high s) h.nx h.ny
  have pos := h.positive.trans lo
  have nr : ((R+2 : ℕ) : ℚ) - ((x+y : ℕ) : ℚ) = remMass R x y := by
    unfold remMass
    push_cast
    ring
  have nb : ((B+t.step.x.i+t.step.y.i : ℕ) : ℚ) -
      ((t.step.x.i*x+t.step.y.i*y : ℕ) : ℚ) = remMoment t.step B x y := by
    unfold remMoment
    push_cast
    ring
  obtain ⟨r,er,cr⟩ := residual nr pos
  obtain ⟨b,eb,cb⟩ := residual nb ((mul_nonneg h.moment pos).trans lower)
  rw [← cr] at lo hi lower upper
  rw [← cb] at lower upper
  refine ⟨x,y,r,b,dx,dy,er,eb,h.under.trans lo,?_,lower,upper⟩
  have ceiling : r < t.nextCap+1 := by exact_mod_cast hi.trans_lt h.over
  exact Nat.le_of_lt_succ ceiling

end SunAffine
end

-- SunMidBlock
section
namespace SunMiddle
open SunTotals SunBlock SunAffine SunFour

set_option maxHeartbeats 1000000 in
def slots (f : Endgame) : List Move → List Slot
  | [] => [⟨f.p,f.F,0⟩,⟨f.p+1,f.F,0⟩,⟨f.p+f.D,f.F,0⟩,⟨f.p+f.D+1,f.F,0⟩]
  | t::ts => ⟨t.step.x.i,t.step.x.F,1⟩ :: ⟨t.step.y.i,t.step.y.F,1⟩ :: slots f ts

set_option maxHeartbeats 1000000 in
def Valid (K : ℕ) (f : Endgame) : Region → List Move → Prop
  | a, [] => a.cap ≤ f.N ∧ a.high ≤ K
  | a, t::ts => Legal a t ∧ Valid K f t.dest ts

set_option maxHeartbeats 1000000 in
def Matches (ss : List Slot) (xs : List Row) : Prop :=
  xs.map Prod.fst = ss.map Slot.site ∧
    ∀ i x, (i,x) ∈ xs → ∃ s ∈ ss, i=s.site ∧ 0 < x ∧ x ∣ s.modulus

set_option maxHeartbeats 1000000 in
private theorem push {ss : List Slot} {xs : List Row} {i x F n : ℕ}
    (h : 0 < x ∧ x ∣ F) (a : Matches ss xs) :
    Matches (⟨i,F,n⟩::ss) ((i,x)::xs) := by
  refine ⟨by simp only [List.map_cons,a.1],?_⟩
  intro j y hj
  rcases List.mem_cons.mp hj with e | g
  · cases e
    exact ⟨_,List.mem_cons_self,rfl,h⟩
  · obtain ⟨s,hs,w⟩ := a.2 _ _ g
    exact ⟨s,List.mem_cons_of_mem _ hs,w⟩

set_option maxHeartbeats 1000000 in
theorem construct {K R B : ℕ} {f : Endgame} {a : Region} {ts : List Move}
    (ok : Ready f K) (table : Local f)
    (plan : Valid K f a ts) (s : Inside a R B) :
    ∃ xs : List Row, Matches (slots f ts) xs ∧
      mass xs = mass (base (slots f ts)) + f.T + R ∧
      moment xs = moment (base (slots f ts)) + f.Z + B := by
  induction ts generalizing a R B with
  | nil =>
    obtain ⟨hn,hk⟩ := plan
    have hB : B ≤ K*R := by
      have top := s.2.2.2.trans (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg R))
      exact_mod_cast top
    obtain ⟨u,x,v,y,hu,hx,hv,hy,me,mo⟩ := correctLocal ok table (s.2.1.trans hn) hB
    refine ⟨[(f.p,u),(f.p+1,x),(f.p+f.D,v),(f.p+f.D+1,y)],?_,?_,?_⟩
    · exact push hu (push hx (push hv (push hy ⟨rfl,by simp⟩)))
    · simp only [slots,base,mass]
      omega
    · simp only [slots,base,moment,Nat.mul_zero]
      omega
  | cons t ts ih =>
    obtain ⟨h,next⟩ := plan
    obtain ⟨x,y,r,b,dx,dy,em,ez,inside⟩ := advance h s
    obtain ⟨ys,fit,me,mo⟩ := ih next inside
    refine ⟨(t.step.x.i,x)::(t.step.y.i,y)::ys,push dx (push dy fit),?_,?_⟩
    · simp only [slots,base,mass]
      omega
    · simp only [slots,base,moment,Nat.mul_one]
      omega

set_option maxHeartbeats 1000000 in
private theorem totals (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons x xs ih =>
    obtain ⟨i,t⟩ := x
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

set_option maxHeartbeats 1000000 in
theorem build {k n r G R B : ℕ} {f : Endgame} {a : Region} {ts : List Move}
    (fixed : List Row) (hr : 0 < r)
    (ok : Ready f (k-1)) (table : Local f)
    (plan : Valid (k-1) f a ts) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (slots f ts).map Slot.site).Perm (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (flex : ∀ s ∈ slots f ts, ∀ i : Fin k, i.val=s.site →
      s.modulus ∣ Nat.lcm G (cap i))
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (slots f ts)) + f.T + R ≤ (k-1).factorial)
    (target : (mass fixed + mass (base (slots f ts)) + f.T + R) * r +
      (moment fixed + moment (base (slots f ts)) + f.Z + B) = n) :
    Block k n G := by
  obtain ⟨xs,fit,me,mo⟩ := construct ok table plan initial
  have p : ((fixed++xs).map Prod.fst).Perm (List.range k) := by
    rw [List.map_append,fit.1]
    exact perm
  have apart := (List.nodup_append.mp (perm.nodup_iff.mpr List.nodup_range)).2.2
  obtain ⟨c,mem,pin,hm,hb⟩ := SunLayout.vector p
  rw [(totals fixed xs).1,me,← Nat.add_assoc,← Nat.add_assoc] at hm
  rw [(totals fixed xs).2,mo,← Nat.add_assoc,← Nat.add_assoc] at hb
  refine ⟨r,hr,c,?_,?_,hm.trans_le small,by rw [hm,hb,target]⟩
  · intro i
    rcases List.mem_append.mp (mem i) with h | h
    · obtain ⟨pos,dvd⟩ := already i _ h
      exact ⟨pos,Or.inl dvd⟩
    · obtain ⟨u,hu,eq,pos,dvd⟩ := fit.2 _ _ h
      refine ⟨pos,Or.inr (Or.inl ⟨dvd_trans dvd (flex u hu i eq),?_⟩)⟩
      intro z hz zk
      obtain ⟨j,hj,x,hx,_⟩ := guarded z hz zk
      refine ⟨j,?_,hj i⟩
      intro e
      apply apart j.val (List.mem_map.mpr ⟨(j.val,x),hx,rfl⟩)
        u.site (List.mem_map.mpr ⟨u,hu,rfl⟩)
      exact (congrArg Fin.val e).trans eq
  · intro z hz zk
    obtain ⟨j,hj,x,hx,dvd⟩ := guarded z hz zk
    refine ⟨j,hj,?_⟩
    rw [pin j x (List.mem_append_left _ hx)]
    exact dvd

end SunMiddle
end

-- SunBase
section
namespace SunExact
open Finset
def G (k : ℕ) : ℕ :=
  Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id)

def BlockAt (k : ℕ) : Prop := ∀ n : ℕ, k.factorial ≤ n →
    SunBlock.Block k n (G k)

end SunExact
end

-- SunMidReady
section
namespace SunMiddle
open SunFour SunTerminal SunBlock SunAffine SunTotals

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem supports {k : ℕ} (lo : 23 ≤ k) (hi : k ≤ 49) :
    (forLength k).d.F ∣ SunExact.G k := by
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def Fits (k : ℕ) (s : Site) : Prop :=
  ∀ i : Fin k, i.val=s.i → s.F ∣ Nat.lcm (SunExact.G k) (cap i)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
def Free (k : ℕ) (ts : List Move) : Prop :=
  ∀ t ∈ ts, Fits k t.step.x ∧ Fits k t.step.y

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 10000 in
theorem allFree {k p D D₀ : ℕ} {ts : List Move}
    (s : Space k p D D₀) (free : Free k ts) :
    ∀ b ∈ slots (terminal k p D D₀) ts, ∀ i : Fin k, i.val=b.site →
      b.modulus ∣ Nat.lcm (SunExact.G k) (cap i) := by
  have f : (terminal k p D D₀).F ∣ SunExact.G k := supports s.bottom s.top
  induction ts with
  | nil =>
    intro b hb i _
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> exact f.trans (Nat.dvd_lcm_left _ _)
  | cons t ts ih =>
    obtain ⟨x,y⟩ := free t List.mem_cons_self
    intro b hb i eq
    simp only [slots,List.mem_cons] at hb
    rcases hb with rfl | rfl | ht
    · exact x i eq
    · exact y i eq
    · exact ih (fun u hu => free u (List.mem_cons_of_mem _ hu)) b ht i eq

end SunMiddle
end

-- SunIndependent
section

end

-- SunDefects
section
open Finset
namespace SunDefects

theorem truncated {α : Type*} (s : Finset α) (f : α → ℕ) (b : ℕ) :
    (∑ i ∈ s, (f i-b)) ≤ (∑ i ∈ s, f i)-b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    omega

theorem generic {α : Type*} [Fintype α] [DecidableEq α] {M : ℕ} (x : α → ℕ)
    (hm : M ≠ 0) (hx : ∀ i, x i ≠ 0) (hd : M ∣ ∏ i, x i) :
    (∏ i, M / Nat.gcd M (∏ j ∈ univ.erase i, x j)) ∣ M := by
  let W := ∏ i, x i
  let w := fun i => ∏ j ∈ univ.erase i, x j
  let g := fun i => Nat.gcd M (w i)
  let d := fun i => M / g i
  have hw (i) : w i ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have hp : W ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => hx j)
  have hg (i) : g i ≠ 0 := Nat.gcd_ne_zero_left hm
  have eq (i) : d i * g i = M := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hn (i) : d i ≠ 0 := by
    intro h
    exact hm ((eq i).symm.trans (by rw [h,zero_mul]))
  change (∏ i, d i) ∣ M
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr (fun i _ => hn i)) hm).mp
  intro p
  have low : M.factorization p ≤ W.factorization p :=
    (Nat.factorization_le_iff_dvd hm hp).mpr hd p
  let excess := W.factorization p-M.factorization p
  have each (i) : (d i).factorization p = (x i).factorization p - excess := by
    have e : x i * w i = W := Finset.mul_prod_erase _ x (mem_univ i)
    have e1 := congrArg (fun a : ℕ => a.factorization p) e
    have e2 := congrArg (fun a : ℕ => a.factorization p) (eq i)
    rw [Nat.factorization_mul (hx _) (hw _),Finsupp.add_apply] at e1
    rw [Nat.factorization_mul (hn _) (hg _),Finsupp.add_apply] at e2
    have e3 : (g i).factorization p = min (M.factorization p) ((w i).factorization p) := by
      dsimp only [g]
      rw [Nat.factorization_gcd hm (hw i), Finsupp.inf_apply]
    dsimp only [excess]
    omega
  rw [Nat.factorization_prod_apply (fun i _ => hn i)]
  simp_rw [each]
  refine (truncated univ (fun i => (x i).factorization p) excess).trans ?_
  rw [← Nat.factorization_prod_apply (fun i _ => hx i)]
  change W.factorization p - (W.factorization p - M.factorization p) ≤ M.factorization p
  omega

def loss {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  (k-1).factorial / SunBlock.available r i

theorem product {k r : ℕ} (hr : 0 < r) :
    (∏ i : Fin k, loss r i) ∣ (k-1).factorial := by
  apply generic (fun i : Fin k => r+i.val) (Nat.factorial_ne_zero _)
    (fun i => (Nat.add_pos_left hr _).ne')
  rw [Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
  exact dvd_trans (Nat.factorial_dvd_factorial (Nat.sub_le k 1))
    (r.factorial_dvd_ascFactorial k)

theorem cap_dvd {k r : ℕ} (i : Fin k) : SunBlock.cap i ∣ SunBlock.available r i := by
  refine Nat.dvd_gcd ?_ (OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1.slotCap_dvd_W i)
  have e : Nat.choose (k-1) i.val * i.val.factorial * (k-1-i.val).factorial = (k-1).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega)
  rw [mul_assoc] at e
  exact ⟨Nat.choose (k-1) i.val,by rw [mul_comm]; exact e.symm⟩

end SunDefects
end

-- PrimeBound
section
namespace SunPrimeBound
open Nat Finset

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def over (n : ℕ) : ℕ :=
  if n ≤ 60 ∨ n.gcd (Nat.factorial 60) = 1 then 1 else 0

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
private theorem bound_next (n : ℕ) :
    (n+1).primeCounting ≤ n.primeCounting + over (n+1) := by
  simp only [← primesLE_card_eq_primeCounting, primesLE_succ]
  split
  next hp =>
    rw [Finset.card_insert_of_notMem (Nat.notMem_primesLE n)]
    have h : n+1 ≤ 60 ∨ (n+1).gcd (Nat.factorial 60) = 1 := by
      by_cases hn : n+1 ≤ 60
      · exact Or.inl hn
      · exact Or.inr (hp.coprime_factorial_of_lt (by omega)).gcd_eq_one
    simp only [over, if_pos h, le_refl]
  next => exact Nat.le_add_right _ _

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, b, c => decide (b ≤ c)
  | r+1, a, b, c =>
    let b' := b + over (a+1)
    decide (a+1 < 4096 ∨ 25*b' ≤ 4*(a+1)) && scan r (a+1) b' c

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem scan_ok {r a b c : ℕ} (test : scan r a b c = true)
    (hb : a.primeCounting ≤ b) :
    (a+r).primeCounting ≤ c ∧
      ∀ n, a < n → n ≤ a+r → 4096 ≤ n → 25*n.primeCounting ≤ 4*n := by
  induction r generalizing a b with
  | zero =>
    simp only [scan, decide_eq_true_eq] at test
    exact ⟨hb.trans test,by intros; omega⟩
  | succ r ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at test
    have step := (bound_next a).trans (Nat.add_le_add_right hb (over (a+1)))
    obtain ⟨endpt,rest⟩ := ih test.2 step
    rw [show a+r.succ = a+1+r by omega]
    refine ⟨endpt,?_⟩
    intro n hlo hhi hn
    by_cases he : n = a+1
    · subst n
      omega
    · exact rest n (by omega) hhi hn

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def boxes : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | c :: cs, a, b => scan 256 a b c && boxes cs (a+256) c

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem boxes_ok {cs : List ℕ} {a b : ℕ} (h : boxes cs a b = true)
    (hb : a.primeCounting ≤ b) :
    ∀ n, a < n → n ≤ a+256*cs.length → 4096 ≤ n → 25*n.primeCounting ≤ 4*n := by
  induction cs generalizing a b with
  | nil => simp only [List.length_nil]; intros; omega
  | cons c cs ih =>
    simp only [boxes, Bool.and_eq_true] at h
    obtain ⟨endpt,before⟩ := scan_ok h.1 hb
    intro n hlo hhi hn
    rw [List.length_cons] at hhi
    by_cases le : n ≤ a+256
    · exact before n hlo le hn
    · exact ih h.2 endpt n (by omega) (by omega) hn

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
def cs : List ℕ := [97, 140, 178, 215, 250, 285, 321, 352, 385, 418, 452, 482, 511, 545, 576, 609, 640, 671, 701, 738, 764, 798, 835, 865, 902, 930, 967, 996, 1027, 1063, 1096, 1128, 1160, 1193, 1225, 1261, 1297, 1328, 1362, 1395, 1427, 1461, 1495, 1528, 1560, 1589, 1626, 1661, 1696, 1729, 1764, 1797, 1828, 1860, 1896, 1927, 1962, 1996, 2030, 2068, 2100, 2135, 2171, 2203]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem range_check : boxes cs 0 0 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem base {n : ℕ} (lo : 4096 ≤ n) (hi : n ≤ 16384) :
    25*n.primeCounting ≤ 4*n := by
  have h : cs.length = 64 := by decide
  exact boxes_ok range_check (by simp) n (by omega) (by rw [h]; omega) lo

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem upper_half {n : ℕ} (h : 16384 ≤ n) :
    13*(n.primeCounting - ((n+1)/2).primeCounting) ≤ n := by
  let m := (n+1)/2
  let s := primesLE n \ primesLE m
  have hm : m ≤ n := by unfold m; omega
  have lower : (2^13)^s.card ≤ ∏ p ∈ s, p := by
    calc
      _ = ∏ _p ∈ s, (2^13 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ s, p := by
        refine Finset.prod_le_prod (by intros; omega) ?_
        intro p hp
        simp only [s, Finset.mem_sdiff, Nat.mem_primesLE, m] at hp
        by_contra small
        exact hp.2 ⟨by omega,hp.1.2⟩
  have dvd : (∏ p ∈ s, p) ∣ Nat.choose n m := by
    refine Finset.prod_primes_dvd _ (fun _ hp =>
      (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).prime) ?_
    intro p hp
    simp only [s, Finset.mem_sdiff, Nat.mem_primesLE] at hp
    have pgt : m < p := by
      by_contra hn
      exact hp.2 ⟨by omega,hp.1.2⟩
    exact hp.1.2.dvd_choose pgt (by unfold m at *; omega) hp.1.1
  have pow := lower.trans ((Nat.le_of_dvd (Nat.choose_pos hm) dvd).trans
    (Nat.choose_le_two_pow n m))
  have card : s.card = n.primeCounting - m.primeCounting := by
    rw [show s = primesLE n \ primesLE m from rfl, Finset.card_sdiff_of_subset
      (Nat.primesLE_mono hm), primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  rw [← pow_mul, card] at pow
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp pow

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem main (n : ℕ) (h : 4096 ≤ n) : 25*n.primeCounting ≤ 4*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 16384
    · exact base h small
    have a := upper_half (n := n) (by omega)
    have b := ih ((n+1)/2) (by omega) (by omega)
    omega

end SunPrimeBound
end

-- SunOwners
section
open Finset
namespace SunStart

def owners {k : ℕ} (J : ℕ → Fin k) : Finset (Fin k) := k.primesBelow.image J

def payment {k : ℕ} (J : ℕ → Fin k) (i : Fin k) : ℕ :=
  ∏ p ∈ k.primesBelow with J p = i, p ^ (SunBlock.cap i).factorization p

theorem cap_pos {k : ℕ} (i : Fin k) : 0 < SunBlock.cap i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem partial_prod (s : Finset ℕ) {m : ℕ} (h : 0 < m) :
    (∏ p ∈ s, p^m.factorization p) ∣ m := by
  let t := s ∪ m.primeFactors
  have sub : m.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ m.factorization p = m := by
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = m := (Nat.prod_primeFactors_pow_factorization h.ne').symm
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ m.factorization p)
    subset_union_left).trans hprod.dvd

theorem pay_cap {k : ℕ} (J : ℕ → Fin k) (i : Fin k) :
    payment J i ∣ SunBlock.cap i := partial_prod _ (cap_pos i)

theorem pay_pos {k : ℕ} (J : ℕ → Fin k) (i : Fin k) : 0 < payment J i := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primesBelow (Finset.mem_filter.mp hp).1).pos _

theorem pay_max {k : ℕ} (J : ℕ → Fin k) {p : ℕ} (hp : p.Prime) (h : p < k) :
    p ^ (SunBlock.cap (J p)).factorization p ∣ payment J (J p) :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨h,hp⟩, rfl⟩)

theorem cap_budget {k : ℕ} (i : Fin k) : SunBlock.cap i ∣ (k-1).factorial :=
  (SunDefects.cap_dvd (r := 1) i).trans (Nat.gcd_dvd_left _ _)

theorem pay_product {k : ℕ} (J : ℕ → Fin k) :
    (∏ i ∈ owners J, payment J i) ∣ (k-1).factorial := by
  let f := fun p : ℕ => p ^ (SunBlock.cap (J p)).factorization p
  have e : (∏ i ∈ owners J, payment J i) = ∏ p ∈ k.primesBelow, f p := by
    rw [← Finset.prod_fiberwise_of_maps_to
      (show ∀ p ∈ k.primesBelow, J p ∈ owners J from fun p hp => mem_image_of_mem J hp) f]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro p hp
    dsimp only [f]
    rw [(mem_filter.mp hp).2]
  rw [e]
  apply dvd_trans _ (partial_prod k.primesBelow (Nat.factorial_pos (k-1)))
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p
    ((Nat.factorization_le_iff_dvd (cap_pos (J p)).ne' (Nat.factorial_ne_zero _)).mpr
      (cap_budget (J p)) p)

theorem pay_odd {k : ℕ} (J : ℕ → Fin k) {i : Fin k} (ne : J 2 ≠ i) :
    ¬2 ∣ payment J i := by
  intro hd
  obtain ⟨p,hp,d⟩ := Nat.prime_two.prime.exists_mem_finset_dvd hd
  obtain ⟨prime,pay⟩ := mem_filter.mp hp
  have e : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow d
  have t := (Nat.dvd_prime (Nat.prime_of_mem_primesBelow prime)).mp e
  rcases t with h|h
  · omega
  · exact ne (by rw [h]; exact pay)

theorem pay_small {k : ℕ} (J : ℕ → Fin k) {i : Fin k} (ne : J 2 ≠ i) :
    payment J i ≤ (k-1).factorial / 2^((k-1).factorial.factorization 2) := by
  apply (Nat.le_div_iff_mul_le (pow_pos (by decide : 0 < (2:ℕ)) _)).mpr
  apply Nat.le_of_dvd (Nat.factorial_pos _)
  exact (Nat.prime_two.coprime_pow_of_not_dvd (pay_odd J ne)).mul_dvd_of_dvd_of_dvd
    ((pay_cap J i).trans (cap_budget i)) (Nat.ordProj_dvd _ _)

theorem owner_count {k : ℕ} (J : ℕ → Fin k) : (owners J).card ≤ k.primeCounting := by
  refine Finset.card_image_le.trans ?_
  rw [Nat.primesBelow_card_eq_primeCounting',← Nat.primeCounting_sub_one]
  exact Nat.monotone_primeCounting (Nat.sub_le _ _)

end SunStart
end

-- SunStartAPI
section
namespace SunStart

def Selection (k n : ℕ) : Prop :=
  ∀ ell : ℕ, 2^ell ≤ k → k < 2^(ell+1) → ∀ s : ℕ, 0 < s →
    (31 : ℕ).factorial ∣ s → s ≤ (k-1).factorial →
    ∃ r q : ℕ, ∃ fixed : List SunTotals.Row,
      0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧ 25*fixed.length ≤ 4*k ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      (let h := k/2-1-2^(ell+1)/32
       let M := (k-1).factorial
       SunTotals.mass fixed ≤ max (h.factorial*(k-1-h).factorial)
         (M / 2^(M.factorization 2)) + k*Nat.sqrt M)

end SunStart
end

-- SunCircle
section
namespace SunStart
open Finset

theorem circle (n L : ℕ) (hl : 0 < L) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ ∃ b : ℕ,
      q*n ≤ b*(32*L)+L ∧ b*(32*L) ≤ q*n+L := by
  let D := 32*L
  let v := fun i : ℕ => i*n % D
  let a := fun i : ℕ => i*n / D
  have decomp (i) : v i + a i * D = i*n := by
    rw [Nat.mul_comm (a i) D]
    exact Nat.mod_add_div _ _
  have inside (i j : ℕ) (e : v i / L = v j / L) : v i ≤ v j + L := by
    have a1 := Nat.mod_add_div (v i) L
    have a2 := Nat.mod_add_div (v j) L
    have a3 := Nat.mod_lt (v i) hl
    rw [e] at a1
    omega
  by_contra! no
  let bin := fun i : ℕ => v i / L
  have map : Set.MapsTo bin (↑(Icc (1:ℕ) 31)) (↑(Icc (1:ℕ) 30)) := by
    intro i h
    obtain ⟨ih,iu⟩ := Finset.mem_Icc.mp h
    have l : L < v i := by
      by_contra! e
      have j := no i ih iu (a i)
      have := decomp i
      change (i*n ≤ a i*D+L → i*n+L < a i*D) at j
      omega
    have u : v i < 31 * L := by
      by_contra! e
      have j := no i ih iu (a i + 1)
      have := decomp i
      have sub : v i < D := Nat.mod_lt _ (by dsimp [D]; omega)
      change (i*n ≤ (a i+1)*D+L → i*n+L < (a i+1)*D) at j
      rw [Nat.add_mul, Nat.one_mul] at j
      have hd : D = 32*L := rfl
      omega
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hl).mpr (by omega)
    · have h' := (Nat.div_lt_iff_lt_mul hl).mpr u
      exact Nat.le_of_lt_succ h'
  have clash (i j : ℕ) (hij : j < i) (hu : i ≤ 31) (e : bin i = bin j) : False := by
    have left := inside i j e
    have right := inside j i e.symm
    have e1 := decomp i
    have e2 := decomp j
    have le : a j ≤ a i := Nat.div_le_div_right (Nat.mul_le_mul_right n hij.le)
    have t := no (i-j) (by omega) (by omega) (a i - a j)
    change ((i-j)*n ≤ (a i-a j)*D+L → (i-j)*n+L < (a i-a j)*D) at t
    rw [Nat.sub_mul,Nat.sub_mul] at t
    omega
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (show (Icc (1:ℕ) 30).card < (Icc (1:ℕ) 31).card by decide) map
  rcases lt_or_gt_of_ne ne with h|h
  · exact clash j i h (Finset.mem_Icc.mp hj).2 e.symm
  · exact clash i j h (Finset.mem_Icc.mp hi).2 e

end SunStart
end

-- SunPosition
section
namespace SunStart

theorem scale {B s : ℕ} (n : ℕ) (hb : 32 ∣ B) (pb : 0 < B)
    (ps : 0 < s) (div : (31 : ℕ).factorial ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ 0 < s/q ∧ s/q ≤ s ∧
      n ≤ b*B*(s/q)+(B/32)*(s/q) ∧ b*B*(s/q) ≤ n+(B/32)*(s/q) := by
  have fac := Nat.mul_div_cancel' hb
  have pos : 0 < B/32 := by omega
  obtain ⟨q,hl,hu,b,left,right⟩ := circle n ((B/32)*s) (Nat.mul_pos pos ps)
  have qd : q ∣ s := (Nat.dvd_factorial hl hu).trans div
  have qs := Nat.mul_div_cancel' qd
  have h : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  rw [← Nat.mul_assoc 32, fac] at left right
  refine ⟨q,b,hl,hu,h,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q*n ≤ b*(B*s)+(B/32)*s := left
      _ = b*(B*(q*(s/q)))+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q * (b*B*(s/q)) = b*(B*(q*(s/q))) := by ring
      _ = b*(B*s) := by rw [qs]
      _ ≤ q*n+(B/32)*s := right
      _ = q*n+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

theorem round_start {n k S : ℕ} (hs : 0 < S) (hk : 3 ≤ k) (target : k*S ≤ n) :
    ∃ r : ℕ, 0 < r ∧ (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S := by
  let x := 2*n+S-k*S
  let r := x/(2*S)
  have e := Nat.mod_add_div x (2*S)
  have v := Nat.mod_lt x (show 0 < 2*S by omega)
  have u : 3*S ≤ k*S := Nat.mul_le_mul_right _ hk
  have b : 0 < r := (Nat.le_div_iff_mul_le (show 0 < 2*S by omega)).mpr
    (by dsimp [x]; omega)
  have h : x = 2*n+S-k*S := rfl
  change x % (2*S) + 2*S*r = x at e
  rw [show 2*S*r=2*r*S by ring] at e
  refine ⟨r,b,?_,?_⟩
  · rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul]
    omega
  · rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega

def Central {k : ℕ} (r B : ℕ) (h : ℕ) (j : Fin k) : Prop :=
  h ≤ j.val ∧ h ≤ k-1-j.val ∧ B ∣ r+j.val

theorem central {n k S B r b : ℕ} (hs : 0 < S) (hk : 50 ≤ k) (hb : B ≤ 2*k)
    (lo : (2*r+k-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+k+1)*S)
    (left : n ≤ b*B*S+(B/32)*S) (right : b*B*S ≤ n+(B/32)*S) :
    ∃ j : Fin k, Central r B (k/2-1-B/32) j := by
  have a : 2*r+k-1 ≤ 2*(b*B)+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  have c : 2*(b*B) ≤ 2*r+k+1+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  refine ⟨⟨b*B-r,by omega⟩,?_,?_,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp
    rw [Nat.add_sub_of_le (show r ≤ b*B by omega)]
    exact dvd_mul_left _ _

theorem position {k n s ell : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n)
    (low : 2^ell ≤ k) (high : k < 2^(ell+1)) (ps : 0 < s)
    (div : (31 : ℕ).factorial ∣ s) (lim : s ≤ (k-1).factorial) :
    ∃ r q : ℕ, 0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      ∃ j : Fin k, Central r (2^(ell+1)) (k/2-1-2^(ell+1)/32) j := by
  have he : 5 ≤ ell+1 := by
    by_contra! f
    have h : 2^(ell+1) ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) f.le
    omega
  have hb : 32 ∣ (2:ℕ)^(ell+1) := pow_dvd_pow 2 he
  obtain ⟨q,b,ql,qu,h,p,left,right⟩ := scale n hb (pow_pos (by decide) _) ps div
  have hl : k*(s/q) ≤ n := by
    apply (Nat.mul_le_mul_left k (p.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,pr,back,ahead⟩ := round_start h (by omega) hl
  have hu : 2^(ell+1) ≤ 2*k := by rw [pow_succ]; omega
  exact ⟨r,q,pr,ql,qu,⟨back,ahead⟩,central h hk hu back ahead left right⟩

theorem top_two {k ell r h : ℕ} {j : Fin k}
    (hr : 0 < r) (hu : k < 2^(ell+1)) (c : Central r (2^(ell+1)) h j)
    (i : Fin k) (le : (r+j.val).factorization 2 ≤ (r+i.val).factorization 2) : i = j := by
  have d : 2^(ell+1) ∣ r+i.val :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
    (((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp c.2.2).trans le)
  ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with e|e
  · have := Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) (Nat.dvd_sub c.2.2 d)
    omega
  · have := Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) (Nat.dvd_sub d c.2.2)
    omega

end SunStart
end

-- SunCost
section
namespace SunStart
open Finset

theorem sum_budget {α : Type*} {M C : ℕ} (s : Finset α) (f : α → ℕ)
    (hm : 0 < M) (all : (∏ i ∈ s, f i) ∣ M)
    (bound : ∀ i ∈ s, f i ≤ C) :
    ∑ i ∈ s, f i ≤ C + s.card * Nat.sqrt M := by
  classical
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image s f ne
  have each (i) (hi : i ∈ s.erase j) : f i ≤ Nat.sqrt M := by
    obtain ⟨e,mem⟩ := Finset.mem_erase.mp hi
    apply Nat.le_sqrt.mpr
    refine (Nat.mul_le_mul_left (f i) (h i mem)).trans (Nat.le_of_dvd hm ?_)
    have sub : ({i,j} : Finset α) ⊆ s := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact mem
      · exact hj
    have d := (Finset.prod_dvd_prod_of_subset _ _ f sub).trans all
    simpa [Finset.prod_insert,e] using d
  rw [← Finset.add_sum_erase _ f hj]
  apply Nat.add_le_add (bound j hj)
  calc
    _ ≤ ∑ _i ∈ s.erase j, Nat.sqrt M := Finset.sum_le_sum each
    _ = (s.erase j).card * Nat.sqrt M := by simp
    _ ≤ s.card * Nat.sqrt M := Nat.mul_le_mul_right _ (Finset.card_le_card (erase_subset _ _))

theorem opposite_bound {h n i : ℕ} (lo : h ≤ i) (hi : h+i ≤ n) :
    i.factorial*(n-i).factorial ≤ h.factorial*(n-h).factorial := by
  have step (j : ℕ) (hj : j ≤ n/2) (le : h ≤ j) : n.choose h ≤ n.choose j := by
    induction j, le using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  have c : n.choose h ≤ n.choose i := by
    rcases le_or_gt i (n/2) with l|l
    · exact step i l lo
    · rw [← Nat.choose_symm (show i ≤ n by omega)]
      exact step _ (by omega) (by omega)
  have e1 := Nat.choose_mul_factorial_mul_factorial (show h ≤ n by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (show i ≤ n by omega)
  rw [Nat.mul_assoc] at e1 e2
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show h ≤ n by omega))
  exact (Nat.mul_le_mul_right _ c).trans (e2.trans e1.symm).le

noncomputable def rows {k : ℕ} (J : ℕ → Fin k) : List SunTotals.Row :=
  (owners J).toList.map (fun i => (i.val,payment J i))

theorem rows_mass {k : ℕ} (J : ℕ → Fin k) :
    SunTotals.mass (rows J) = ∑ i ∈ owners J, payment J i := by
  have e (is : List (Fin k)) :
      SunTotals.mass (is.map (fun i => (i.val,payment J i))) = (is.map (payment J)).sum := by
    induction is with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,SunTotals.mass,List.sum_cons,ih]
  exact (e _).trans (Finset.sum_map_toList _ _)

theorem cost {k h : ℕ} (J : ℕ → Fin k) (lo : h ≤ (J 2).val)
    (hi : h ≤ k-1-(J 2).val) :
    let M := (k-1).factorial
    SunTotals.mass (rows J) ≤ max (h.factorial*(k-1-h).factorial)
      (M/2^(M.factorization 2)) + k*Nat.sqrt M := by
  dsimp only
  rw [rows_mass]
  have count : (owners J).card ≤ k :=
    (Finset.card_le_univ _).trans (Fintype.card_fin k).le
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  apply sum_budget _ _ (Nat.factorial_pos _) (pay_product J)
  intro i _
  by_cases e : J 2 = i
  · subst i
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans
    exact opposite_bound lo (by omega)
  · exact (pay_small J e).trans (le_max_right _ _)

end SunStart
end

-- SunSelection
section
namespace SunStart
open Finset

def Maxima {k : ℕ} (r : ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k,
    (r+i.val).factorization p ≤ (r+(J p).val).factorization p

theorem choose_max {k : ℕ} (r : ℕ) (hk : 0 < k) : ∃ J : ℕ → Fin k, Maxima r J := by
  have n : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have ex (p : ℕ) : ∃ j : Fin k, ∀ i : Fin k,
      (r+i.val).factorization p ≤ (r+j.val).factorization p := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) n
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  exact ⟨fun p => (ex p).choose, fun p => (ex p).choose_spec⟩

theorem distinct {k : ℕ} (J : ℕ → Fin k) : ((rows J).map Prod.fst).Nodup := by
  simp only [rows, List.map_map,Function.comp_def]
  exact (owners J).nodup_toList.map Fin.val_injective

theorem all_lt {k : ℕ} (J : ℕ → Fin k) : ∀ x ∈ rows J, x.1 < k := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact i.isLt

theorem fixed_goods {k : ℕ} (J : ℕ → Fin k) (i : Fin k) (x : ℕ)
    (h : (i.val,x) ∈ rows J) : 0 < x ∧ x ∣ SunBlock.cap i := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  obtain ⟨eq,ex⟩ := Prod.mk.inj e
  have ji : j = i := Fin.ext eq
  subst j
  subst x
  exact ⟨pay_pos J i,pay_cap J i⟩

theorem protected_rows {k r : ℕ} {J : ℕ → Fin k} (mx : Maxima r J) :
    SunBlock.Protected k r (rows J) := by
  intro p hp lt
  have mem : J p ∈ owners J := mem_image_of_mem J (Nat.mem_primesBelow.mpr ⟨lt,hp⟩)
  exact ⟨J p,mx p,payment J (J p),List.mem_map.mpr
    ⟨J p,Finset.mem_toList.mpr mem,rfl⟩,pay_max J hp lt⟩

theorem selection {k n : ℕ} (hk : 4096 ≤ k) (hn : k.factorial ≤ n) : Selection k n := by
  intro ell low high s ps div lim
  obtain ⟨r,q,pr,ql,qu,center,j,central⟩ :=
    position (by omega) hn low high ps div lim
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have align : J 2 = j := top_two pr high central (J 2) (mx 2 j)
  have count : 25*(rows J).length ≤ 4*k := by
    rw [rows,List.length_map,Finset.length_toList]
    exact (Nat.mul_le_mul_left 25 (owner_count J)).trans (SunPrimeBound.main k hk)
  refine ⟨r,q,rows J,pr,ql,qu,center,distinct J,all_lt J,count,fixed_goods J,
    protected_rows mx,?_⟩
  dsimp only
  apply cost
  · rw [align]
    exact central.1
  · rw [align]
    exact central.2.1

end SunStart
end

-- SunSmaller
section
namespace SunStart
open Finset

def SmallSelection (k n : ℕ) : Prop :=
  ∀ ell : ℕ, 2^ell ≤ k → k < 2^(ell+1) → ∀ s : ℕ, 0 < s →
    (Finset.Icc 1 31).lcm id ∣ s → s ≤ (k-1).factorial →
    ∃ r q : ℕ, ∃ fixed : List SunTotals.Row,
      0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧ fixed.length ≤ k.primeCounting' ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      (let h := k/2-1-2^(ell+1)/32
       let M := (k-1).factorial
       SunTotals.mass fixed ≤ max (h.factorial*(k-1-h).factorial)
         (M / 2^(M.factorization 2)) + k.primeCounting'*Nat.sqrt M)

theorem scale_lcm {B s : ℕ} (n : ℕ) (hb : 32 ∣ B) (pb : 0 < B)
    (ps : 0 < s) (div : (Finset.Icc 1 31).lcm id ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ 0 < s/q ∧ s/q ≤ s ∧
      n ≤ b*B*(s/q)+(B/32)*(s/q) ∧ b*B*(s/q) ≤ n+(B/32)*(s/q) := by
  have fac := Nat.mul_div_cancel' hb
  have pos : 0 < B/32 := by omega
  obtain ⟨q,hl,hu,b,left,right⟩ := circle n ((B/32)*s) (Nat.mul_pos pos ps)
  have qd : q ∣ s := (Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨hl,hu⟩)).trans div
  have qs := Nat.mul_div_cancel' qd
  have h : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  rw [← Nat.mul_assoc 32, fac] at left right
  refine ⟨q,b,hl,hu,h,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q*n ≤ b*(B*s)+(B/32)*s := left
      _ = b*(B*(q*(s/q)))+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q * (b*B*(s/q)) = b*(B*(q*(s/q))) := by ring
      _ = b*(B*s) := by rw [qs]
      _ ≤ q*n+(B/32)*s := right
      _ = q*n+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

theorem position_lcm {k n s ell : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n)
    (low : 2^ell ≤ k) (high : k < 2^(ell+1)) (ps : 0 < s)
    (div : (Finset.Icc 1 31).lcm id ∣ s) (lim : s ≤ (k-1).factorial) :
    ∃ r q : ℕ, 0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      ∃ j : Fin k, Central r (2^(ell+1)) (k/2-1-2^(ell+1)/32) j := by
  have he : 5 ≤ ell+1 := by
    by_contra! f
    have h : 2^(ell+1) ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) f.le
    omega
  have hb : 32 ∣ (2:ℕ)^(ell+1) := pow_dvd_pow 2 he
  obtain ⟨q,b,ql,qu,h,p,left,right⟩ := scale_lcm n hb (pow_pos (by decide) _) ps div
  have hl : k*(s/q) ≤ n := by
    apply (Nat.mul_le_mul_left k (p.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,pr,back,ahead⟩ := round_start h (by omega) hl
  have hu : 2^(ell+1) ≤ 2*k := by rw [pow_succ]; omega
  exact ⟨r,q,pr,ql,qu,⟨back,ahead⟩,central h hk hu back ahead left right⟩

theorem owner_exact {k : ℕ} (J : ℕ → Fin k) :
    (owners J).card ≤ k.primeCounting' := by
  rw [← Nat.primesBelow_card_eq_primeCounting']
  exact Finset.card_image_le

theorem cost_exact {k h : ℕ} (J : ℕ → Fin k) (lo : h ≤ (J 2).val)
    (hi : h ≤ k-1-(J 2).val) :
    let M := (k-1).factorial
    SunTotals.mass (rows J) ≤ max (h.factorial*(k-1-h).factorial)
      (M/2^(M.factorization 2)) + k.primeCounting'*Nat.sqrt M := by
  dsimp only
  rw [rows_mass]
  have count : (owners J).card ≤ k.primeCounting' := owner_exact J
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _)
  apply sum_budget _ _ (Nat.factorial_pos _) (pay_product J)
  intro i _
  by_cases e : J 2 = i
  · subst i
    apply le_trans _ (le_max_left _ _)
    apply (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans
    exact opposite_bound lo (by omega)
  · exact (pay_small J e).trans (le_max_right _ _)

theorem small_selection {k n : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n) : SmallSelection k n := by
  intro ell low high s ps div lim
  obtain ⟨r,q,pr,ql,qu,center,j,central⟩ :=
    position_lcm hk hn low high ps div lim
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have align : J 2 = j := top_two pr high central (J 2) (mx 2 j)
  have count : (rows J).length ≤ k.primeCounting' := by
    rw [rows,List.length_map,Finset.length_toList]
    exact owner_exact J
  refine ⟨r,q,rows J,pr,ql,qu,center,distinct J,all_lt J,count,fixed_goods J,
    protected_rows mx,?_⟩
  dsimp only
  apply cost_exact
  · rw [align]
    exact central.1
  · rw [align]
    exact central.2.1

end SunStart
end

-- SunMidCircle
section
namespace SunMiddle
open Finset SunStart

set_option maxHeartbeats 1200000 in
theorem circle {w L : ℕ} (n : ℕ) (hw : 1 ≤ w) (hl : 0 < L) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ w ∧
      q*n ≤ b*((w+1)*L)+L ∧ b*((w+1)*L) ≤ q*n+L := by
  let D := (w+1)*L
  let v := fun i : ℕ => i*n % D
  let a := fun i : ℕ => i*n / D
  have decomp (i) : v i+a i*D=i*n := by
    rw [Nat.mul_comm (a i) D]
    exact Nat.mod_add_div _ _
  have inside (i j : ℕ) (e : v i / L = v j / L) : v i ≤ v j + L := by
    have a₁ := Nat.mod_add_div (v i) L
    have a₂ := Nat.mod_add_div (v j) L
    have a₃ := Nat.mod_lt (v i) hl
    rw [e] at a₁
    omega
  by_contra no
  have away (i b : ℕ) (h : 1 ≤ i) (u : i ≤ w) (l : i*n ≤ b*D+L) : i*n+L < b*D :=
    lt_of_not_ge fun e => no ⟨i,b,h,u,l,e⟩
  let bin := fun i : ℕ => v i / L
  have map : Set.MapsTo bin (↑(Icc (1 : ℕ) w)) (↑(Icc (1 : ℕ) (w-1))) := by
    intro i h
    obtain ⟨ih,iu⟩ := Finset.mem_Icc.mp h
    have d := decomp i
    have l : L < v i := by
      by_contra! e
      have j := away i (a i) ih iu (by omega)
      omega
    have u : v i < w*L := by
      have sub : v i < D := Nat.mod_lt _ (Nat.mul_pos (by omega) hl)
      have e : D = w*L+L := by unfold D; ring
      have j := away i (a i+1) ih iu (by rw [Nat.add_mul,Nat.one_mul];omega)
      rw [Nat.add_mul,Nat.one_mul] at j
      omega
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hl).mpr (by omega)
    · have j := (Nat.div_lt_iff_lt_mul hl).mpr u
      unfold bin
      omega
  have clash (i j : ℕ) (hij : j < i) (hu : i ≤ w) (e : bin i = bin j) : False := by
    have left := inside i j e
    have right := inside j i e.symm
    have e₁ := decomp i
    have e₂ := decomp j
    have le : a j ≤ a i := Nat.div_le_div_right (Nat.mul_le_mul_right n hij.le)
    have t := away (i-j) (a i-a j) (by omega) (by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at t
    omega
  have card : (Icc (1 : ℕ) (w-1)).card < (Icc (1 : ℕ) w).card := by
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card map
  rcases lt_or_gt_of_ne ne with h|h
  · exact clash j i h (Finset.mem_Icc.mp hj).2 e.symm
  · exact clash i j h (Finset.mem_Icc.mp hi).2 e

set_option maxHeartbeats 1200000 in
theorem scale {w s : ℕ} (n : ℕ) (hw : 1 ≤ w) (ps : 0 < s)
    (div : (Finset.Icc 1 w).lcm id ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ w ∧ 0 < s/q ∧ s/q ≤ s ∧
      (w+1)*n ≤ (w+1)*(b*32)*(s/q)+32*(s/q) ∧
      (w+1)*(b*32)*(s/q) ≤ (w+1)*n+32*(s/q) := by
  obtain ⟨q,b,ql,qu,left,right⟩ := circle ((w+1)*n) hw (show 0 < 32*s by omega)
  have qd : q ∣ s := (Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨ql,qu⟩)).trans div
  have qs := Nat.mul_div_cancel' qd
  have pos : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  refine ⟨q,b,ql,qu,pos,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ ql
    calc
      _ ≤ b*((w+1)*(32*s))+32*s := left
      _ = b*((w+1)*(32*(q*(s/q))))+32*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ ql
    calc
      _ = b*((w+1)*(32*(q*(s/q)))) := by ring
      _ = b*((w+1)*(32*s)) := by rw [qs]
      _ ≤ q*((w+1)*n)+32*s := right
      _ = q*((w+1)*n)+32*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

set_option maxHeartbeats 1200000 in
private theorem centralIndex {K B S n r W h : ℕ}
    (ps : 0 < S) (pr : 0 < r) (window : W*(2*h)+64 < W*(K+1))
    (lo : (2*r+K-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+K+1)*S)
    (left : W*n ≤ W*B*S+32*S) (right : W*B*S ≤ W*n+32*S) :
    r+h ≤ B ∧ B+h ≤ r+K := by
  have e : (2*r+K-1)+1=2*r+K := by omega
  have below : W*(2*r+K) ≤ W*(2*B)+W+64 := by
    apply Nat.le_of_mul_le_mul_right _ ps
    have eq := congrArg (fun x => W*x*S) e
    have lower := Nat.mul_le_mul_left W lo
    linarith only [eq,lower,left]
  have above : W*(2*B) ≤ W*(2*r+K)+W+64 := by
    apply Nat.le_of_mul_le_mul_right _ ps
    have upper := Nat.mul_le_mul_left W hi
    linarith only [upper,right]
  constructor
  · by_contra! bad
    have v := Nat.mul_le_mul_left W (show B+1 ≤ r+h by omega)
    linarith only [v,below,window]
  · by_contra! bad
    have v := Nat.mul_le_mul_left W (show r+K+1 ≤ B+h by omega)
    linarith only [v,above,window]

set_option maxHeartbeats 1200000 in
theorem position {k w s h n : ℕ} (hk : 33 ≤ k) (hn : k.factorial ≤ n)
    (hw : 1 ≤ w) (ps : 0 < s) (div : (Finset.Icc 1 w).lcm id ∣ s)
    (lim : s ≤ (k-1).factorial)
    (window : (w+1)*(2*h)+64 < (w+1)*k) (unique : k-1-h < 32) :
    ∃ q r : ℕ, ∃ J : ℕ → Fin k, 1 ≤ q ∧ q ≤ w ∧ 0 < r ∧ Maxima r J ∧
      h ≤ (J 2).val ∧ h ≤ k-1-(J 2).val ∧
      (2*r+(k-1)-1)*(s/q) ≤ 2*n ∧ 2*n ≤ (2*r+(k-1)+1)*(s/q) := by
  obtain ⟨q,b,ql,qu,hs,cap,left,right⟩ := scale n hw ps div
  have target : (k-1)*(s/q) ≤ n := by
    apply (Nat.mul_le_mul (Nat.sub_le k 1) (cap.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,hr,lo,hi⟩ := round_start hs (by omega) target
  have win : (w+1)*(2*h)+64 < (w+1)*(k-1+1) := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  obtain ⟨hl,hu⟩ := centralIndex hs hr win lo hi left right
  let i : Fin k := ⟨b*32-r,by omega⟩
  have divi : 2^5 ∣ r+i.val := by
    change 32 ∣ r+(b*32-r)
    rw [Nat.add_sub_of_le (by omega : r ≤ b*32)]
    exact dvd_mul_left _ _
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have divj : 2^5 ∣ r+(J 2).val :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
      (((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp divi).trans (mx 2 i))
  have a : h ≤ i.val := by unfold i; dsimp; omega
  have c : i.val+h ≤ k-1 := by unfold i; dsimp; omega
  have e : (J 2).val = i.val := by
    by_contra ne
    have range := (J 2).isLt
    rcases lt_or_gt_of_ne ne with f|f
    · have step := Nat.le_of_dvd (show 0 < r+i.val-(r+(J 2).val) by omega)
        (Nat.dvd_sub divi divj)
      omega
    · have step := Nat.le_of_dvd (show 0 < r+(J 2).val-(r+i.val) by omega)
        (Nat.dvd_sub divj divi)
      omega
  exact ⟨q,r,J,ql,qu,hr,mx,by omega,by omega,lo,hi⟩

end SunMiddle
end

-- SunCentered
section
namespace SunMiddle
open SunTotals SunStart Finset

set_option maxHeartbeats 1200000 in
def deviation (K i : ℕ) : ℕ := (2*i-K)+(K-2*i)

set_option maxHeartbeats 1200000 in
private theorem weightBudget {α : Type*} {M C K : ℕ} (s : Finset α)
    (f g : α → ℕ) (hm : 0 < M) (all : (∏ i ∈ s, f i) ∣ M)
    (bounded : ∀ i ∈ s, g i ≤ K) (cost : ∀ i ∈ s, g i * f i ≤ C) :
    ∑ i ∈ s, g i * f i ≤ C + K*(s.card * Nat.sqrt M) := by
  classical
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image s f ne
  have each (i) (hi : i ∈ s.erase j) : g i * f i ≤ K*Nat.sqrt M := by
    obtain ⟨e,mem⟩ := Finset.mem_erase.mp hi
    apply Nat.mul_le_mul (bounded i mem)
    apply Nat.le_sqrt.mpr
    refine (Nat.mul_le_mul_left (f i) (h i mem)).trans (Nat.le_of_dvd hm ?_)
    have sub : ({i,j} : Finset α) ⊆ s := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact mem
      · exact hj
    have d := (Finset.prod_dvd_prod_of_subset _ _ f sub).trans all
    simpa [Finset.prod_insert,e] using d
  rw [← Finset.add_sum_erase _ (fun i => g i * f i) hj]
  apply Nat.add_le_add (cost j hj)
  calc
    _ ≤ ∑ _i ∈ s.erase j, K*Nat.sqrt M := Finset.sum_le_sum each
    _ = (s.erase j).card * (K*Nat.sqrt M) := by simp
    _ ≤ s.card * (K*Nat.sqrt M) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card (erase_subset _ _))
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
theorem rows_moment {k : ℕ} (J : ℕ → Fin k) :
    moment (rows J) = ∑ i ∈ owners J, i.val*payment J i := by
  have e (is : List (Fin k)) :
      moment (is.map (fun i => (i.val,payment J i))) =
        (is.map (fun i => i.val*payment J i)).sum := by
    induction is with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,moment,List.sum_cons,ih]
  exact (e _).trans (Finset.sum_map_toList _ _)

set_option maxHeartbeats 1200000 in
def Centered (K M Z : ℕ) (rs : List Row) : Prop :=
  mass rs ≤ M ∧ 2*moment rs ≤ K*mass rs+Z ∧ K*mass rs ≤ 2*moment rs+Z

set_option maxHeartbeats 1200000 in
theorem centeredOfWeights {k C Z : ℕ} {J : ℕ → Fin k}
    (m : mass (rows J) ≤ C)
    (cost : ∑ i ∈ owners J, deviation (k-1) i.val * payment J i ≤ Z) :
    Centered (k-1) C Z (rows J) := by
  refine ⟨m,?_,?_⟩
  · apply le_trans _ (Nat.add_le_add_left cost _)
    rw [rows_mass,rows_moment,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : 2*i.val ≤ (k-1)+deviation (k-1) i.val := by unfold deviation; omega
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h
  · apply le_trans _ (Nat.add_le_add_left cost _)
    rw [rows_mass,rows_moment,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : k-1 ≤ 2*i.val+deviation (k-1) i.val := by unfold deviation; omega
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h

set_option maxHeartbeats 1200000 in
def peak (k h : ℕ) := h.factorial * (k-1-h).factorial

set_option maxHeartbeats 1200000 in
def oddPart (k : ℕ) := (k-1).factorial / 2^((k-1).factorial.factorization 2)

set_option maxHeartbeats 1200000 in
def incidental (k : ℕ) := k.primeCounting' * Nat.sqrt (k-1).factorial

set_option maxHeartbeats 1200000 in
def ownerMass (k h : ℕ) := max (peak k h) (oddPart k) + incidental k

set_option maxHeartbeats 1200000 in
def ownerMoment (k h : ℕ) :=
  max ((k-1-2*h)*peak k h) ((k-1)*oddPart k) + (k-1)*incidental k

set_option maxHeartbeats 1200000 in
theorem centered {k h : ℕ} (J : ℕ → Fin k)
    (lo : h ≤ (J 2).val) (hi : h ≤ k-1-(J 2).val) :
    Centered (k-1) (ownerMass k h) (ownerMoment k h) (rows J) := by
  let g := fun i : Fin k => deviation (k-1) i.val
  have bounded (i : Fin k) (_ : i ∈ owners J) : g i ≤ k-1 := by
    unfold g deviation
    omega
  have cost (i : Fin k) (hi' : i ∈ owners J) :
      g i * payment J i ≤ max ((k-1-2*h)*peak k h) ((k-1)*oddPart k) := by
    by_cases e : J 2 = i
    · subst i
      apply le_trans _ (le_max_left _ _)
      apply Nat.mul_le_mul (by unfold g deviation;omega)
      exact (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans (opposite_bound lo (by omega))
    · apply le_trans _ (le_max_right _ _)
      exact Nat.mul_le_mul (bounded i hi') (pay_small J e)
  apply centeredOfWeights (cost_exact J lo hi)
  have bill := weightBudget (owners J) (payment J) g (Nat.factorial_pos _)
    (pay_product J) bounded cost
  exact bill.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (owner_exact J))) _)

set_option maxHeartbeats 1200000 in
theorem initialOwners {k w s h n : ℕ} (hk : 33 ≤ k) (hn : k.factorial ≤ n)
    (hw : 1 ≤ w) (ps : 0 < s) (div : (Finset.Icc 1 w).lcm id ∣ s)
    (lim : s ≤ (k-1).factorial)
    (window : (w+1)*(2*h)+64 < (w+1)*k) (unique : k-1-h < 32) :
    ∃ q r : ℕ, ∃ fixed : List Row, 1 ≤ q ∧ q ≤ w ∧ 0 < r ∧
      (2*r+(k-1)-1)*(s/q) ≤ 2*n ∧ 2*n ≤ (2*r+(k-1)+1)*(s/q) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧
      fixed.length ≤ k.primeCounting' ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      Centered (k-1) (ownerMass k h) (ownerMoment k h) fixed := by
  obtain ⟨q,r,J,ql,qu,hr,mx,lo,hi,left,right⟩ := position hk hn hw ps div lim window unique
  refine ⟨q,r,rows J,ql,qu,hr,left,right,distinct J,all_lt J,?_,fixed_goods J,
    protected_rows mx,centered J lo hi⟩
  rw [rows,List.length_map,Finset.length_toList]
  exact owner_exact J

end SunMiddle
end

-- SunResidual
section
namespace SunMiddle
open SunAffine

set_option maxHeartbeats 1200000 in
def Close (K n r S W e : ℕ) : Prop :=
  W*(2*r+K)*S ≤ 2*W*n+e*S ∧ 2*W*n ≤ W*(2*r+K)*S+e*S

set_option maxHeartbeats 1200000 in
theorem closeOfNearest {r K S n : ℕ} (hr : 0 < r)
    (lo : (2*r+K-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+K+1)*S) :
    Close K n r S 1 1 := by
  have e : (2*r+K-1)+1 = 2*r+K := by omega
  have h := congrArg (fun y => y*S) e
  constructor <;> linarith only [lo,hi,h]

set_option maxHeartbeats 1200000 in
structure Start (a : Region) (K S C Z W e : ℕ) : Prop where
  pos : 0 < W
  mass : C ≤ S
  lower : a.minMass ≤ (S : ℚ)-C
  upper : S ≤ a.cap
  low : 0 ≤ a.low
  left : 2*a.low ≤ K
  right : (K : ℚ) ≤ 2*a.high
  smallL : ((e*S+W*Z : ℕ) : ℚ) ≤ (W : ℚ)*(K-2*a.low)*((S : ℚ)-C)
  smallU : ((e*S+W*Z : ℕ) : ℚ) ≤ (W : ℚ)*(2*a.high-K)*((S : ℚ)-C)

set_option maxHeartbeats 1200000 in
private theorem middle {K n r S C Z W e M J R : ℕ} {a : Region}
    (start : Start a K S C Z W e) (near : Close K n r S W e)
    (paid : M ≤ C) (bound₁ : 2*J ≤ K*M+Z) (bound₂ : K*M ≤ 2*J+Z)
    (sum : M+R=S) :
    a.low*R ≤ (n : ℚ)-S*r-J ∧ (n : ℚ)-S*r-J ≤ a.high*R := by
  have rel : (S : ℚ)-C ≤ R := by
    have q : S ≤ C+R := by omega
    apply sub_le_iff_le_add.mpr
    rw [add_comm]
    exact_mod_cast q
  have pos : 0 < (W : ℚ) := by exact_mod_cast start.pos
  have d : 0 < (2 : ℚ)*W := mul_pos (by decide) pos
  have cash : (W : ℚ)*K*(M+(R : ℚ)) = (W : ℚ)*K*S := by
    exact_mod_cast congrArg (fun t => W*K*t) sum
  obtain ⟨nl,nu⟩ := near
  have j₁ := Nat.mul_le_mul_left W bound₁
  have j₂ := Nat.mul_le_mul_left W bound₂
  have nl' : (W : ℚ)*(2*r+K)*S ≤ 2*(W : ℚ)*n+e*S := by exact_mod_cast nl
  have nu' : 2*(W : ℚ)*n ≤ (W : ℚ)*(2*r+K)*S+e*S := by exact_mod_cast nu
  have b₁ : (W : ℚ)*(2*J) ≤ (W : ℚ)*(K*M+Z) := by exact_mod_cast j₁
  have b₂ : (W : ℚ)*(K*M) ≤ (W : ℚ)*(2*J+Z) := by exact_mod_cast j₂
  constructor
  · have h := start.smallL.trans
      (mul_le_mul_of_nonneg_left rel (mul_nonneg pos.le (sub_nonneg.mpr start.left)))
    push_cast at h
    apply le_of_mul_le_mul_left _ d
    linarith only [h,nl',b₁,cash]
  · have h := start.smallU.trans
      (mul_le_mul_of_nonneg_left rel (mul_nonneg pos.le (sub_nonneg.mpr start.right)))
    push_cast at h
    apply le_of_mul_le_mul_left _ d
    linarith only [h,nu',b₂,cash]

set_option maxHeartbeats 1200000 in
theorem initialResidual {K n r S C Z W e M J : ℕ} {a : Region}
    (start : Start a K S C Z W e) (near : Close K n r S W e)
    (paid : M ≤ C) (bound₁ : 2*J ≤ K*M+Z) (bound₂ : K*M ≤ 2*J+Z) :
    ∃ R B : ℕ, Inside a R B ∧ M+R=S ∧ S*r+(J+B)=n := by
  let R := S-M
  have total : M+R = S := Nat.add_sub_of_le (paid.trans start.mass)
  obtain ⟨lo,hi⟩ := middle start near paid bound₁ bound₂ total
  have residual : S*r+J ≤ n := by
    have h := (mul_nonneg start.low (Nat.cast_nonneg R)).trans lo
    have e : (S : ℚ)*r+J ≤ n := by linarith only [h]
    exact_mod_cast e
  let B := n-(S*r+J)
  have exactB : (n : ℚ)-S*r-J = B := by
    unfold B
    rw [Nat.cast_sub residual,Nat.cast_add,Nat.cast_mul]
    ring
  rw [exactB] at lo hi
  have hR : (S : ℚ)-C ≤ R := by
    have h : S ≤ R+C := by omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  refine ⟨R,B,⟨start.lower.trans hR,?_,lo,hi⟩,total,?_⟩
  · exact (Nat.sub_le S M).trans start.upper
  · unfold B
    omega

end SunMiddle
end

-- SunOwned
section
namespace SunMiddle
open SunAffine SunBlock SunFour SunTerminal SunTotals

set_option maxHeartbeats 1600000 in
def ones (us : List ℕ) : List Row := us.map fun i => (i,1)

set_option maxHeartbeats 1600000 in
def extras (us : List ℕ) (f : Endgame) (ts : List Move) : List Row :=
  ones us ++ base (slots f ts)

set_option maxHeartbeats 1600000 in
def fullMass (k C : ℕ) := C+k+2*(forLength k).U

set_option maxHeartbeats 1600000 in
def fullSkew (k Z : ℕ) := Z+(k-1)*(k+2*(forLength k).U)

set_option maxHeartbeats 1600000 in
def Layout (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∃ p D D₀ : ℕ, ∃ us : List ℕ, ∃ a : Region, ∃ ts : List Move,
    let f := terminal k p D D₀
    Space k p D D₀ ∧
    (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k) ∧
    Free k ts ∧ Start a (k-1) S (fullMass k C) (fullSkew k Z) W e ∧
    Valid (k-1) f a ts

set_option maxHeartbeats 1600000 in
private theorem plus (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons u xs ih =>
    obtain ⟨i,x⟩ := u
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

set_option maxHeartbeats 1600000 in
private theorem ordinary {xs : List Row} {K : ℕ}
    (ok : ∀ r ∈ xs, r.1 ≤ K ∧ r.2 ≤ 1) :
    mass xs ≤ xs.length ∧ moment xs ≤ K*mass xs := by
  induction xs with
  | nil => simp [mass,moment]
  | cons r xs ih =>
    obtain ⟨i,x⟩ := r
    have li : i ≤ K := (ok _ List.mem_cons_self).1
    have lx : x ≤ 1 := (ok _ List.mem_cons_self).2
    obtain ⟨m,b⟩ := ih (fun r h => ok r (List.mem_cons_of_mem _ h))
    simp only [mass,moment,List.length_cons,Nat.mul_add]
    exact ⟨by omega,Nat.add_le_add (Nat.mul_le_mul_right _ li) b⟩

set_option maxHeartbeats 1600000 in
private theorem baseFacts (f : Endgame) (ts : List Move) :
    (base (slots f ts)).map Prod.fst = (slots f ts).map Slot.site ∧
    ∀ r ∈ base (slots f ts), r.2 ≤ 1 := by
  induction ts with
  | nil => simp [slots,base]
  | cons t ts ih =>
    refine ⟨by simp [slots,base,ih.1],?_⟩
    intro r hr
    simp only [slots,base,List.mem_cons] at hr
    rcases hr with rfl|rfl|h
    · exact le_rfl
    · exact le_rfl
    · exact ih.2 r h

set_option maxHeartbeats 1600000 in
private theorem onesSites (us : List ℕ) : (ones us).map Prod.fst = us := by
  simp [ones,List.map_map,Function.comp_def]

set_option maxHeartbeats 1600000 in
private theorem extraBounds {k : ℕ} {paid us : List ℕ} {f : Endgame} {ts : List Move}
    (perm : (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k)) :
    mass (extras us f ts) ≤ k ∧ moment (extras us f ts) ≤ (k-1)*mass (extras us f ts) := by
  have p : (paid ++ (extras us f ts).map Prod.fst).Perm (List.range k) := by
    rw [extras,List.map_append,onesSites,(baseFacts f ts).1,← List.append_assoc]
    exact perm
  have l := p.length_eq
  simp only [List.length_append,List.length_map,List.length_range] at l
  have ok : ∀ r ∈ extras us f ts, r.1 ≤ k-1 ∧ r.2 ≤ 1 := by
    intro r hr
    have rm := p.mem_iff.mp (List.mem_append_right paid (List.mem_map.mpr ⟨r,hr,rfl⟩))
    have h : r.1 < k := List.mem_range.mp rm
    refine ⟨by omega,?_⟩
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact le_rfl
    · exact (baseFacts f ts).2 r h
  obtain ⟨m,b⟩ := ordinary ok
  exact ⟨m.trans (by omega),b⟩

set_option maxHeartbeats 1600000 in
private theorem addBudget {k C Z u v T Y m j : ℕ}
    (paid : m ≤ C) (b₁ : 2*j ≤ (k-1)*m+Z) (b₂ : (k-1)*m ≤ 2*j+Z)
    (base₁ : u ≤ k) (base₂ : v ≤ (k-1)*u)
    (end₁ : T ≤ 2*(forLength k).U) (end₂ : Y ≤ (k-1)*T) :
    m+u+T ≤ fullMass k C ∧
    2*(j+v+Y) ≤ (k-1)*(m+u+T)+fullSkew k Z ∧
    (k-1)*(m+u+T) ≤ 2*(j+v+Y)+fullSkew k Z := by
  unfold fullMass fullSkew
  have cap := Nat.mul_le_mul_left (k-1) (Nat.add_le_add base₁ end₁)
  simp only [Nat.mul_add] at cap ⊢
  omega

end SunMiddle
end

-- SunUpper
section
namespace SunMiddle
open SunBlock SunAffine SunTotals

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
structure Setup where
  w : ℕ
  h : ℕ
  slope : ℕ

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def parameters : ℕ → Setup
  | 33 => ⟨10,13,15014775206948111986214786760⟩
  | 34 => ⟨8,13,249982018733650063155907657080⟩
  | 35 => ⟨8,13,5380019050649186934748687502160⟩
  | 36 => ⟨8,14,119570244774960141901158638425200⟩
  | 37 => ⟨7,14,1860438484984485069620360006697780⟩
  | 38 => ⟨7,14,52803590858561153336099903488975260⟩
  | 39 => ⟨7,15,925658844776901828789710196232077360⟩
  | 40 => ⟨7,15,31849089348781421522029269077090130240⟩
  | 41 => ⟨9,17,200240691134253409472777452584628776000⟩
  | 42 => ⟨7,16,7750342547326785766803811670971659056220⟩
  | 43 => ⟨7,17,151799541467864180305670048581344919706820⟩
  | 44 => ⟨7,17,5757597134080684441213031550716969738712900⟩
  | 45 => ⟨7,18,71117294550960204308744101544877888761907960⟩
  | 46 => ⟨7,18,2822219103305360027438676499493142781116607140⟩
  | 47 => ⟨8,19,51841835070689630579454738907372597863935522040⟩
  | 48 => ⟨7,19,2903203006032326981962671480757501807324463393700⟩
  | 49 => ⟨7,20,13131616942702928597364261267291832133974004906340⟩
  | _ => ⟨0,0,0⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def Applicable (k : ℕ) (z : Setup) : Prop :=
  1 ≤ z.w ∧ 0 < z.slope ∧ (Finset.Icc 1 z.w).lcm id ∣ z.slope ∧
  z.slope ≤ (k-1).factorial ∧ (z.w+1)*(2*z.h)+64 < (z.w+1)*k ∧ k-1-z.h < 32

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem validParameters {k : ℕ} (lo : 33 ≤ k) (hi : k ≤ 49) :
    Applicable k (parameters k) := by
  unfold Applicable
  interval_cases k <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
def UpperTables (k : ℕ) : Prop :=
  let z := parameters k
  ∀ q : ℕ, 1 ≤ q → q ≤ z.w →
  ∀ paid : List ℕ, paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ k.primeCounting' →
  Layout k (z.slope/q) 1 1 (ownerMass k z.h) (ownerMoment k z.h) paid

end SunMiddle
end

-- SunRouting
section
namespace SunRouting
open SunSpacing SunAffine SunMiddle SunTerminal SunFour SunTotals

set_option maxHeartbeats 1400000 in
structure Route where
  shape : Pattern
  steps : ℕ
  entry : ℕ → SunSpacing.Pair → Region

set_option maxHeartbeats 1400000 in
def Uses (k : ℕ) (x : SunSpacing.Pair) (m : Move) : Prop :=
  m.step.x.i=x.p ∧ m.step.y.i=x.q ∧ Fits k m.step.x ∧ Fits k m.step.y

set_option maxHeartbeats 1400000 in
structure LegalRoute (r : Route) : Prop where
  enough : Enough r.shape
  small : 23 ≤ r.shape.k
  large : r.shape.k ≤ 49
  bottom : (forLength r.shape.k).lo ≤ r.shape.D₀
  tight : r.shape.D₀ ≤ 10
  upper : r.shape.k ≤ (forLength r.shape.k).hi+2*r.shape.s+2
  positive : 1 ≤ r.steps
  length : r.steps ≤ r.shape.s+r.shape.J
  step : ∀ j, j+1 < r.steps → ∀ x y,
    Zone r.shape j x → Zone r.shape (j+1) y → Links r.shape j x y →
    ∃ m : Move, Uses r.shape.k x m ∧ Legal (r.entry j x) m ∧ m.dest=r.entry (j+1) y
  last : ∀ j, j+1 = r.steps → ∀ x, Zone r.shape j x →
    ∃ m : Move, Uses r.shape.k x m ∧ Legal (r.entry j x) m ∧
      m.dest.cap ≤ cutoff r.shape.k r.shape.D₀ ∧ m.dest.high ≤ (r.shape.k-1 : ℕ)

set_option maxHeartbeats 1400000 in
def Entry (r : Route) (S W e C Z : ℕ) : Prop :=
  ∀ x, Zone r.shape 0 x →
    Start (r.entry 0 x) (r.shape.k-1) S (fullMass r.shape.k C)
      (fullSkew r.shape.k Z) W e

set_option maxHeartbeats 1400000 in
def active : List Move → List ℕ
  | [] => []
  | m::ms => m.step.x.i :: m.step.y.i :: active ms

set_option maxHeartbeats 1400000 in
theorem slotSites (f : Endgame) (ms : List Move) :
    (slots f ms).map Slot.site = active ms ++ four f.p f.D := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp only [slots,List.map_cons,active,List.cons_append,ih]

set_option maxHeartbeats 1400000 in
private theorem routed {r : Route} (ok : LegalRoute r)
    {p D j n : ℕ} {x : SunSpacing.Pair} {xs : List SunSpacing.Pair}
    (ordered : Sequence r.shape j (x::xs)) (length : n ≤ xs.length)
    (left : j+n+1=r.steps) :
    ∃ ms : List Move,
      Valid (r.shape.k-1) (terminal r.shape.k p D r.shape.D₀) (r.entry j x) ms ∧
      Free r.shape.k ms ∧ (active ms).Sublist (sites (x::xs)) := by
  induction n generalizing j x xs with
  | zero =>
    obtain ⟨m,⟨p',q',fit₁,fit₂⟩,legal,cap,endpt⟩ := ok.last j left x ordered.1
    refine ⟨[m],⟨legal,cap,endpt⟩,?_,?_⟩
    · intro t ht
      rw [List.mem_singleton] at ht
      subst t
      exact ⟨fit₁,fit₂⟩
    · rw [active,p',q',sites]
      exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  | succ n ih =>
    cases xs with
    | nil => simp at length
    | cons y ys =>
      obtain ⟨zone,links,tail⟩ := ordered
      obtain ⟨m,⟨p',q',fit₁,fit₂⟩,legal,dest⟩ :=
        ok.step j (by omega) x y zone tail.1 (links y List.mem_cons_self)
      obtain ⟨ms,valid,free,sub⟩ := ih tail (by simp at length;omega) (by omega)
      refine ⟨m::ms,⟨legal,by rw [dest]; exact valid⟩,?_,?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | h
        · exact ⟨fit₁,fit₂⟩
        · exact free _ h
      · rw [active,p',q',sites]
        exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ sub)

set_option maxHeartbeats 1400000 in
theorem obtainLayout {r : Route} (ok : LegalRoute r) {S W e C Z : ℕ}
    (initial : Entry r S W e C Z)
    {paid : List ℕ} (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < r.shape.k)
    (few : paid.length ≤ r.shape.P) : Layout r.shape.k S W e C Z paid := by
  obtain ⟨xs,p,D,len,ordered,lo,hi,room,all⟩ := placement ok.enough nd inBounds few
  have s : Space r.shape.k p D r.shape.D₀ :=
    ⟨ok.small,ok.large,room,ok.bottom,lo,ok.tight,by have h := ok.upper;omega⟩
  have length := ok.length
  have pos := ok.positive
  cases xs with
  | nil => simp at len; omega
  | cons x xs =>
    simp only [List.length_cons] at len
    obtain ⟨ms,valid,free,sub⟩ := routed (p := p) (D := D) ok ordered
      (n := r.steps-1) (by omega) (by omega)
    let f := terminal r.shape.k p D r.shape.D₀
    let flex := (slots f ms).map Slot.site
    have parts : flex.Sublist (sites (x::xs) ++ four p D) := by
      rw [show flex=active ms ++ four f.p f.D from slotSites _ _]
      exact sub.append_right _
    have picked := parts.append_left paid
    have fresh : (paid++flex).Nodup := all.1.sublist picked
    have good : ∀ i ∈ paid++flex, i < r.shape.k :=
      fun i hi => Finset.mem_range.mp (all.2 i (picked.subset hi))
    let us := SunFill.vacant r.shape.k (paid++flex)
    have perm : (paid++us++flex).Perm (List.range r.shape.k) := by
      apply List.Perm.trans (List.perm_append_comm.append_right flex)
      rw [List.append_assoc]
      exact SunFill.complete fresh good
    exact ⟨p,D,r.shape.D₀,us,r.entry 0 x,ms,s,perm,free,initial x ordered.1,valid⟩

set_option maxHeartbeats 1400000 in
def LocalTables (k : ℕ) : Prop :=
  let z := parameters k
  ∀ q : ℕ, 1 ≤ q → q ≤ z.w → ∃ r, r.shape.k=k ∧
    k.primeCounting' ≤ r.shape.P ∧ LegalRoute r ∧
    Entry r (z.slope/q) 1 1 (ownerMass k z.h) (ownerMoment k z.h)

end SunRouting
end

-- SunCriterion
section
namespace SunCriterion
open SunMiddle SunAffine

set_option maxHeartbeats 1400000 in
def lam (k m : ℕ) : ℕ :=
  if k = 25 then 80 else if k = 26 ∧ m = 77 then 43 else 61

set_option maxHeartbeats 1400000 in
def twiceQ (k _m : ℕ) : ℕ := if k = 25 then 86 else 83

set_option maxHeartbeats 1400000 in
def A (k m S e C Z : ℕ) : Prop :=
  100*C + lam k m*S ≤ 100*S ∧
  100*(e*S+m*Z) + m*(100-twiceQ k m)*(k-1)*C ≤ m*(100-twiceQ k m)*(k-1)*S

set_option maxHeartbeats 1400000 in
def region (k m S : ℕ) : Region :=
  let L := (twiceQ k m : ℚ)*(k-1 : ℕ)/200
  ⟨(lam k m : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

set_option maxHeartbeats 1400000 in
def Local (k m S P : ℕ) : Prop :=
  ∃ r : SunRouting.Route, r.shape.k=k ∧ P ≤ r.shape.P ∧ SunRouting.LegalRoute r ∧
    ∀ x, SunSpacing.Zone r.shape 0 x → r.entry 0 x = region k m S

set_option maxHeartbeats 1400000 in
theorem starts {k m S e C Z : ℕ} (hm : 0 < m) (h : A k m S e C Z) :
    Start (region k m S) (k-1) S C Z m e := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(lam k m : ℚ)*S ≤ 100*S := by exact_mod_cast h.1
  have q : twiceQ k m ≤ 100 := by unfold twiceQ; split <;> decide
  have q' : (twiceQ k m : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-twiceQ k m : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
  rw [Nat.cast_sub q,Nat.cast_ofNat] at bound
  refine ⟨hm,mass,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · dsimp [region]
    linarith only [l]
  · dsimp [region]
    positivity
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [bound]
  · dsimp [region]
    linarith only [bound]

set_option maxHeartbeats 1400000 in
theorem layout {k m S P e C Z : ℕ} {paid : List ℕ}
    (hm : 0 < m)
    (h : A k m S e (SunMiddle.fullMass k C) (SunMiddle.fullSkew k Z))
    (cert : Local k m S P)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    SunMiddle.Layout k S m e C Z paid := by
  obtain ⟨r,eq,pmax,ok,source⟩ := cert
  subst k
  apply SunRouting.obtainLayout ok _ nd bd (few.trans pmax)
  intro x hx
  rw [source x hx]
  exact starts hm h

end SunCriterion
end

-- SunCensus
section
namespace SunTail
open Finset

theorem common_le_G {k : ℕ} (_hk : 50 ≤ k) : ((k-1)/2).factorial ∣ SunExact.G k := by
  apply Nat.dvd_gcd (Nat.factorial_dvd_factorial (Nat.div_le_self _ _))
  have hv : (Icc 1 (k/2)).lcm (id : ℕ → ℕ) ∣ (k/2).factorial := by
    apply Finset.lcm_dvd
    intro j hj
    exact Nat.dvd_factorial (m := j) (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
  have hk : k/2 ≤ k := Nat.div_le_self _ _
  have dv := hv.trans (Nat.factorial_dvd_factorial hk)
  apply (Nat.dvd_div_iff_mul_dvd dv).mpr
  exact (mul_dvd_mul hv (Nat.factorial_dvd_factorial (by omega : (k-1)/2 ≤ k-k/2))).trans
    (Nat.factorial_mul_factorial_dvd_factorial hk)

def mark (n : ℕ) : ℕ :=
  if 2 ≤ n ∧ n.gcd (min (n-1) 64).factorial = 1 then 1 else 0

theorem count_step (n : ℕ) :
    (n+1).primeCounting' ≤ n.primeCounting' + mark n := by
  rw [← Nat.primesBelow_card_eq_primeCounting',← Nat.primesBelow_card_eq_primeCounting',
      Nat.primesBelow_succ]
  split
  next hp =>
    have h := hp.two_le
    have e := (hp.coprime_factorial_of_lt (by omega : min (n-1) 64 < n)).gcd_eq_one
    rw [card_insert_of_notMem (by simp [Nat.mem_primesBelow])]
    simp only [mark,if_pos (And.intro h e),le_refl]
  next => exact Nat.le_add_right _ _

def tally : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | n+1, a, b => tally n (a+1) (b+mark a)

theorem tally_ok {n a b : ℕ} (hb : a.primeCounting' ≤ b) :
    (a+n).primeCounting' ≤ tally n a b := by
  induction n generalizing a b with
  | zero => exact hb
  | succ n ih =>
    rw [show a+(n+1) = a+1+n by omega, tally]
    exact ih ((count_step a).trans (Nat.add_le_add_right hb _))

def census (n : ℕ) := tally n 0 0

theorem census_ok (k : ℕ) : k.primeCounting' ≤ census k := by
  simpa only [Nat.zero_add,census] using tally_ok (n := k) (a := 0) (b := 0) (by decide)

theorem count_bound {k n b : ℕ} (h : k ≤ n) (hb : census n ≤ b) :
    k.primeCounting' ≤ b := (Nat.monotone_primeCounting' h).trans ((census_ok n).trans hb)

end SunTail
end

-- SunFold
section

end

-- SunRest
section
namespace SunAdjust
open Finset SunStart SunMiddle SunTotals

set_option maxHeartbeats 1200000 in
theorem rest {α : Type*} [DecidableEq α] {u v M : ℕ} {s : Finset α}
    {i : α} (f : α → ℕ) (hm : 0 < M) (total : ∏ j ∈ s, f j ∣ M)
    (sq : M < (u+1)*(u+1)) (cube : M ≤ v*v*v)
    (hi : i ∈ s) (top : ∀ j ∈ s, f j ≤ f i) :
    ∑ a ∈ s.erase i, f a ≤ u + s.card*v := by
  rcases (s.erase i).eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,sec⟩ := exists_max_image _ f ne
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  have bd : f j ≤ u := by
    have sub : ({j,i} : Finset α) ⊆ s := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact js
      · exact hi
    have prod := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ f sub).trans total)
    simp only [prod_insert (show j ∉ ({i} : Finset α) by simpa using ji),prod_singleton] at prod
    have pp := (Nat.mul_le_mul_left (f j) (top _ js)).trans prod
    by_contra! h
    exact sq.not_ge ((Nat.mul_le_mul h h).trans pp)
  have small (a) (ha : a ∈ (s.erase i).erase j) : f a ≤ v := by
    obtain ⟨aj,h⟩ := mem_erase.mp ha
    obtain ⟨ai,hs⟩ := mem_erase.mp h
    have sub : ({a,j,i} : Finset α) ⊆ s := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact hs
      · exact js
      · exact hi
    have prod := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ f sub).trans total)
    rw [prod_insert (by simp [aj,ai]),prod_insert (by simp [ji]),prod_singleton,← mul_assoc] at prod
    have b := (Nat.mul_le_mul (Nat.mul_le_mul_left (f a) (sec _ h)) (top _ hs)).trans
      (prod.trans cube)
    by_contra! big
    have x1 := Nat.pow_lt_pow_left big (by decide : (3:ℕ) ≠ 0)
    rw [show (3:ℕ) = 2+1 by decide, pow_succ, pow_succ (f a) 2, pow_two,pow_two] at x1
    exact x1.not_ge b
  rw [← Finset.add_sum_erase _ f hj]
  apply Nat.add_le_add bd
  calc
    _ ≤ ∑ _a ∈ (s.erase i).erase j, v := sum_le_sum small
    _ = ((s.erase i).erase j).card*v := by simp
    _ ≤ s.card*v := Nat.mul_le_mul_right _ (card_le_card
      ((erase_subset _ _).trans (erase_subset _ _)))

variable {k c P u v : ℕ} {J : ℕ → Fin k}

set_option maxHeartbeats 1200000 in
def Peak (J : ℕ → Fin k) (i : Fin k) : Prop :=
  i ∈ owners J ∧ ∀ j ∈ owners J, payment J j ≤ payment J i

set_option maxHeartbeats 1200000 in
theorem peak_exists (J : ℕ → Fin k) (hk : 3 ≤ k) : ∃ i : Fin k, Peak J i := by
  have yes : (owners J).Nonempty := ⟨J 2,mem_image_of_mem J
    (Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_two⟩)⟩
  obtain ⟨i,hi,top⟩ := exists_max_image _ (payment J) yes
  exact ⟨i,hi,top⟩

set_option maxHeartbeats 1200000 in
theorem center {i : Fin k} (peak : Peak J i) (price : payment J i ≤ c)
    (bound : k.primeCounting' ≤ P)
    (sq : (k-1).factorial < (u+1)*(u+1)) (cube : (k-1).factorial ≤ v*v*v) :
    Centered (k-1) (c+(u+P*v)) (deviation (k-1) i.val*c+(k-1)*(u+P*v)) (rows J) := by
  have budget := (rest (payment J) (Nat.factorial_pos _) (pay_product J) sq cube
    peak.1 peak.2).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((owner_exact J).trans bound)) u)
  apply centeredOfWeights
  · rw [rows_mass,← add_sum_erase _ _ peak.1]
    exact Nat.add_le_add price budget
  · rw [← add_sum_erase _ _ peak.1]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ price) (le_trans ?_ (Nat.mul_le_mul_left _ budget))
    rw [mul_sum]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by unfold deviation;omega)

end SunAdjust
end

-- SunPrefer
section
open Finset SunStart SunMiddle
namespace SunAdjust
variable {k r p a : ℕ} {J : ℕ → Fin k} {f : ℕ → ℕ}

set_option maxHeartbeats 1200000 in
def Pref (r : ℕ) (f : ℕ → ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k, f i.val < f (J p).val →
    (r+i.val).factorization p < (r+(J p).val).factorization p

set_option maxHeartbeats 1200000 in
theorem prefer (r : ℕ) (f : ℕ → ℕ) (pk : 0 < k) :
    ∃ J : ℕ → Fin k, Maxima r J ∧ Pref r f J := by
  obtain ⟨B,hB⟩ := choose_max r pk
  let x := fun p (i : Fin k) => (r+i.val).factorization p
  have ex (p : ℕ) : ∃ j : Fin k,
      (∀ i, x p i ≤ x p j) ∧ (∀ i : Fin k, f i.val < f j.val → x p i < x p j) := by
    let U := univ.filter (fun i => x p i = x p (B p))
    have ne : U.Nonempty := ⟨B p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨j,hj,least⟩ := exists_min_image U (fun i => f i.val) ne
    have eq := (mem_filter.mp hj).2
    have h (i) : x p i ≤ x p j := (hB p i).trans eq.ge
    refine ⟨j,h,fun i l => lt_of_le_of_ne (h i) ?_⟩
    intro e
    exact l.not_ge (least i (mem_filter.mpr ⟨mem_univ _,e.trans eq⟩))
  exact ⟨fun p => (ex p).choose,fun p => (ex p).choose_spec.1,
    fun p => (ex p).choose_spec.2⟩

set_option maxHeartbeats 1200000 in
theorem among {H : ℕ} (pos : 0 < H) (le : H ≤ k) (r : ℕ) :
    ∃ j : Fin k, H ∣ r+j.val := by
  by_cases d : r%H = 0
  · exact ⟨⟨0,by omega⟩, Nat.dvd_of_mod_eq_zero d⟩
  have b := Nat.mod_lt r pos
  refine ⟨⟨H-r%H,by omega⟩,r/H+1,?_⟩
  change r+(H-r%H) = _
  rw [Nat.mul_add,Nat.mul_one]
  have e := Nat.mod_add_div r H
  omega

set_option maxHeartbeats 1200000 in
theorem gets_from (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J) (i : Fin k)
    (div : p^a ∣ r+i.val) : p^a ∣ r+(J p).val :=
  (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mpr
    (((hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp div).trans (mx p i))

set_option maxHeartbeats 1200000 in
theorem gets_power (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (le : p^a ≤ k) : p^a ∣ r+(J p).val := by
  obtain ⟨i,hi⟩ := among (pow_pos hp.pos _) le r
  exact gets_from hr hp mx i hi

set_option maxHeartbeats 1200000 in
theorem gets_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r f J) (le : p^a ≤ k)
    (other : ∃ i : Fin k, f i.val < f (J p).val ∧
      (i.val = (J p).val+p^a ∨ (J p).val = i.val+p^a)) :
    p*p^a ∣ r+(J p).val := by
  obtain ⟨i,less,e⟩ := other
  have dv := gets_power hr hp mx le
  have d : p^a ∣ r+i.val := by
    rcases e with e|e
    · rw [e,← Nat.add_assoc]
      exact dvd_add dv (dvd_refl _)
    · rw [e,← Nat.add_assoc] at dv
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr dv
  have t := (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp d
  rw [mul_comm,← pow_succ]
  exact (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mpr
    (t.trans_lt (pick p i less))

set_option maxHeartbeats 1200000 in
def against (j x : ℕ) := if j=x then 1 else 0

set_option maxHeartbeats 1200000 in
theorem center_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r (deviation (k-1)) J) (le : p^a ≤ k)
    (far : p^a < deviation (k-1) (J p).val) : p*p^a ∣ r+(J p).val := by
  apply gets_more hr hp mx pick le
  have pp := pow_pos hp.pos a
  unfold deviation at *
  by_cases b : 2*(J p).val ≤ k-1
  · refine ⟨⟨(J p).val+p^a,by omega⟩,?_,Or.inl rfl⟩
    dsimp only
    omega
  · refine ⟨⟨(J p).val-p^a,by omega⟩,?_,Or.inr ?_⟩ <;> dsimp only <;> omega

set_option maxHeartbeats 1200000 in
theorem against_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r (against (J p).val) J) (le : p^a ≤ k)
    (near : p^a ≤ max (J p).val (k-1-(J p).val)) : p*p^a ∣ r+(J p).val := by
  apply gets_more hr hp mx pick le
  have pp := pow_pos hp.pos a
  by_cases b : p^a ≤ (J p).val
  · refine ⟨⟨(J p).val-p^a,by omega⟩,?_,Or.inr ?_⟩
    · simp [against, show (J p).val ≠ (J p).val-p^a by omega]
    · dsimp only
      omega
  · refine ⟨⟨(J p).val+p^a,by omega⟩,?_,Or.inl rfl⟩
    simp [against,hp.ne_zero]

end SunAdjust
end

-- SunRescale
section
open SunMiddle
namespace SunAdjust

set_option maxHeartbeats 1400000 in
def gap (a b : ℕ) := (a-b)+(b-a)

set_option maxHeartbeats 1400000 in
def err (K i m j : ℕ) := 1+gap (m*(2*j)+K) (m*K+2*i)

set_option maxHeartbeats 1400000 in
theorem begin_at {k n S : ℕ} (hk : 3 ≤ k) (hn : k.factorial ≤ n)
    (ps : 0 < S) (lim : S ≤ (k-1).factorial) :
    ∃ r : ℕ, 0 < r ∧ Close (k-1) n r S 1 1 := by
  have h : k*(k-1).factorial = k.factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (Nat.factorial_succ (k-1)).symm
  have bound := (Nat.mul_le_mul_left k lim).trans (h.le.trans hn)
  let r := (2*n+S-(k-1)*S)/(2*S)
  have h2 : 0 < 2*S := by omega
  have hx : (k-1)*S + S = k*S := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have he := Nat.mod_add_div (2*n+S-(k-1)*S) (2*S)
  have ht := Nat.mod_lt (2*n+S-(k-1)*S) h2
  change _ + 2*S*r = _ at he
  have p : 0 < r := (Nat.le_div_iff_mul_le h2).mpr (by omega)
  rw [show 2*S*r = 2*r*S by ring] at he
  refine ⟨r,p,?_⟩
  unfold Close
  simp only [one_mul,mul_one,Nat.add_mul]
  constructor <;> omega

set_option maxHeartbeats 1400000 in
theorem change_block {K n S r m i j : ℕ} (hn : (K+1)*(m*S) ≤ n)
    (cp : Close K n r S 1 1) (ps : 0 < S) (hm : 0 < m)
    (dv : m ∣ r+i) (fit : err K i m j < m*K) :
    ∃ r' : ℕ, 0 < r' ∧ r+i = m*(r'+j) ∧ Close K n r' (m*S) m (err K i m j) := by
  let e := err K i m j
  have b1 : m*(2*j)+K+1 ≤ m*K+2*i+e := by unfold e err gap;omega
  have b2 : m*K+2*i+1 ≤ m*(2*j)+K+e := by unfold e err gap;omega
  obtain ⟨lo,hi⟩ := cp
  simp only [one_mul,mul_one] at lo hi
  have big : 2*(K+1)*m ≤ 2*r+K+1 := by
    apply Nat.le_of_mul_le_mul_right _ ps
    calc
      2*(K+1)*m*S = 2*((K+1)*(m*S)) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ hn
      _ ≤ (2*r+K)*S+S := hi
      _ = _ := by ring
  have pos : m*j < r+i := by
    change e < m*K at fit
    rw [show 2*(K+1)*m=2*(m*K)+2*m by ring] at big
    rw [show m*(2*j)=2*(m*j) by ring] at b1
    omega
  obtain ⟨q,eq⟩ := dv
  rw [eq] at pos
  have hq := Nat.lt_of_mul_lt_mul_left pos
  let t := q-j
  have eq' : r+i = m*(t+j) := by rwa [show t+j = q from Nat.sub_add_cancel hq.le]
  refine ⟨t,Nat.sub_pos_of_lt hq,eq',?_⟩
  have a : (2*t+K)*m+1 ≤ 2*r+K+e := by
    rw [show (2*t+K)*m=2*(m*t)+m*K by ring]
    rw [show m*(2*j)=2*(m*j) by ring] at b2
    rw [Nat.mul_add] at eq'
    omega
  have b : 2*r+K+1 ≤ (2*t+K)*m+e := by
    rw [show (2*t+K)*m=2*(m*t)+m*K by ring]
    rw [show m*(2*j)=2*(m*j) by ring] at b1
    rw [Nat.mul_add] at eq'
    omega
  have x := Nat.mul_le_mul_right S a
  have y := Nat.mul_le_mul_right S b
  simp only [Nat.add_mul,one_mul] at x y lo hi
  have lo' : (2*t+K)*m*S ≤ 2*n+e*S := by simp only [Nat.add_mul];omega
  have hi' : 2*n ≤ (2*t+K)*m*S+e*S := by simp only [Nat.add_mul];omega
  constructor
  · change _ ≤ 2*m*n+e*(m*S)
    convert Nat.mul_le_mul_left m lo' using 1 <;> ring
  · change _ ≤ _+e*(m*S)
    convert Nat.mul_le_mul_left m hi' using 1 <;> ring

end SunAdjust
end

-- SunCell
section
open SunStart SunMiddle Finset
namespace SunAdjust

set_option maxHeartbeats 1000000 in
structure Cell where
  p : ℕ
  a : ℕ
  b : ℕ
  u : ℕ

set_option maxHeartbeats 1000000 in
def Cell.good (h : Cell) (k y : ℕ) : Prop :=
  h.p^h.a ≤ k ∧ h.p^h.b ∣ y ∧ ¬h.u ∣ y

set_option maxHeartbeats 1000000 in
def State (k y : ℕ) (xs : List Cell) : Prop :=
  (∀ x ∈ xs, x.good k y) ∧ ∀ p ∈ k.primesBelow, ∃ x ∈ xs, x.p = p

set_option maxHeartbeats 1000000 in
def lows : List Cell → ℕ
  | [] => 1
  | x::xs => Nat.lcm (x.p^x.b) (lows xs)

set_option maxHeartbeats 1000000 in
theorem lows_dvd {k y : ℕ} {xs : List Cell} (live : State k y xs) : lows xs ∣ y := by
  have yes := live.1
  clear live
  induction xs with
  | nil => exact one_dvd _
  | cons x xs ih =>
    exact Nat.lcm_dvd (yes x List.mem_cons_self).2.1
      (ih (fun w hw => yes w (List.mem_cons_of_mem _ hw)))

set_option maxHeartbeats 1000000 in
def refineCell (p b : ℕ) (on : Bool) (x : Cell) : Cell :=
  if x.p = p then (if on then {x with b := b} else {x with u := p^b}) else x

set_option maxHeartbeats 1000000 in
theorem down {k y : ℕ} {xs : List Cell} (live : State k y xs) (p b : ℕ) (on : Bool)
    (test : on = decide (p^b ∣ y)) : State k y (xs.map (refineCell p b on)) := by
  constructor
  · intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    obtain ⟨h,d,n⟩ := live.1 w hw
    unfold refineCell
    split
    next e =>
      subst p
      split
      next t => exact ⟨h,of_decide_eq_true (test.symm.trans t),n⟩
      next t => exact ⟨h,d,fun u => t (test.trans (decide_eq_true u))⟩
    next => exact ⟨h,d,n⟩
  · intro q hq
    obtain ⟨x,hx,e⟩ := live.2 _ hq
    refine ⟨_,List.mem_map_of_mem hx,?_⟩
    unfold refineCell
    split
    · split <;> exact e
    · exact e

set_option maxHeartbeats 1000000 in
def start (ps : List (ℕ × ℕ)) : List Cell :=
  ps.map fun v => ⟨v.1,v.2,0,0⟩

set_option maxHeartbeats 1000000 in
def initTest (k : ℕ) (ps : List (ℕ × ℕ)) : Bool :=
  decide ((∀ z ∈ ps, z.1^z.2 ≤ k) ∧ (∀ p ∈ k.primesBelow, p ∈ ps.map Prod.fst))

set_option maxHeartbeats 1000000 in
theorem init_ok {k y : ℕ} {ps : List (ℕ × ℕ)} (hy : 0 < y) (h : initTest k ps = true) :
    State k y (start ps) := by
  unfold initTest at h
  obtain ⟨le,cov⟩ := of_decide_eq_true h
  constructor
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨le z hz,by simp,by simp [hy.ne']⟩
  · intro p hp
    obtain ⟨z,hz,e⟩ := List.mem_map.mp (cov p hp)
    exact ⟨_,List.mem_map_of_mem hz,e⟩

end SunAdjust
end

-- SunRational
section
namespace SunAdjust
open SunMiddle

set_option maxHeartbeats 1900000 in
def shiftCost (K i m d j : ℕ) :=
  d + gap (m*(2*j)+d*K) (m*K+d*(2*i))

set_option maxHeartbeats 1900000 in
theorem rationalBlock {K n S r m d i j : ℕ} (hn : (K+1)*(m*S) ≤ n)
    (cp : Close K n r (d*S) 1 1) (ps : 0 < S) (hm : 0 < m)
    (dv : m ∣ d*(r+i)) (fit : shiftCost K i m d j < m*K) :
    ∃ t : ℕ, 0 < t ∧ d*(r+i) = m*(t+j) ∧ Close K n t (m*S) m (shiftCost K i m d j) := by
  let e := shiftCost K i m d j
  have b1 : m*(2*j)+d*K+d ≤ m*K+d*(2*i)+e := by unfold e shiftCost gap;omega
  have b2 : m*K+d*(2*i)+d ≤ m*(2*j)+d*K+e := by unfold e shiftCost gap;omega
  obtain ⟨lo,hi⟩ := cp
  simp only [one_mul,mul_one] at lo hi
  have big : 2*(K+1)*m ≤ d*(2*r+K)+d := by
    apply Nat.le_of_mul_le_mul_right _ ps
    calc
      2*(K+1)*m*S = 2*((K+1)*(m*S)) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ hn
      _ ≤ (2*r+K)*(d*S)+d*S := hi
      _ = _ := by ring
  have id1 : d*(2*r+K) = 2*(d*r)+d*K := by ring
  have id2 : d*(2*i) = 2*(d*i) := by ring
  have id3 : m*(2*j) = 2*(m*j) := by ring
  rw [id2,id3] at b1 b2
  have pos : m*j < d*(r+i) := by
    change e < m*K at fit
    rw [show 2*(K+1)*m=2*(m*K)+2*m by ring,id1] at big
    rw [Nat.mul_add];omega
  obtain ⟨q,eq⟩ := dv
  rw [eq] at pos
  have hq := Nat.lt_of_mul_lt_mul_left pos
  let t := q-j
  have eq' : d*(r+i) = m*(t+j) := by rwa [show t+j = q from Nat.sub_add_cancel hq.le]
  refine ⟨t,Nat.sub_pos_of_lt hq,eq',?_⟩
  rw [Nat.mul_add,Nat.mul_add m] at eq'
  have id4 : (2*t+K)*m = 2*(m*t)+m*K := by ring
  have a : (2*t+K)*m+d ≤ (2*r+K)*d+e := by rw [Nat.mul_comm _ d,id1,id4];omega
  have b : (2*r+K)*d+d ≤ (2*t+K)*m+e := by rw [Nat.mul_comm _ d,id1,id4];omega
  have x := Nat.mul_le_mul_right S a
  have y := Nat.mul_le_mul_right S b
  rw [Nat.add_mul _ _ S,Nat.add_mul _ _ S,mul_assoc (2*r+K)] at x
  rw [Nat.add_mul _ _ S,Nat.add_mul _ _ S,mul_assoc (2*r+K)] at y
  have lo' : (2*t+K)*m*S ≤ 2*n+e*S := by omega
  have hi' : 2*n ≤ (2*t+K)*m*S+e*S := by omega
  constructor
  · change _ ≤ 2*m*n+e*(m*S)
    convert Nat.mul_le_mul_left m lo' using 1 <;> ring
  · change _ ≤ _+e*(m*S)
    convert Nat.mul_le_mul_left m hi' using 1 <;> ring

set_option maxHeartbeats 1900000 in
def Cell.boost (d : ℕ) (x : Cell) : Cell :=
  let a := d.factorization x.p
  let v := x.p^a
  { x with b := x.b+a, u := if x.u.Coprime (d/v) then v*x.u else d*x.u }

set_option maxHeartbeats 1900000 in
theorem boost_live {k y d : ℕ} {xs : List Cell}
    (hd : 0 < d) (live : State k y xs) :
    State k (d*y) (xs.map (Cell.boost d)) := by
  constructor
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨h,div,neg⟩ := live.1 x hx
    let v := x.p^d.factorization x.p
    have vv : v ∣ d := Nat.ordProj_dvd d x.p
    have pv : 0 < v := Nat.pos_of_dvd_of_pos vv hd
    unfold Cell.good Cell.boost
    dsimp only
    refine ⟨h,?_,?_⟩
    · rw [pow_add,mul_comm]
      exact Nat.mul_dvd_mul vv div
    · split
      next co =>
        intro he
        have eq : d*y = v*(d/v*y) := by rw [← mul_assoc,Nat.mul_div_cancel' vv]
        rw [eq] at he
        exact neg (co.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left pv he))
      next =>
        intro he
        exact neg (Nat.dvd_of_mul_dvd_mul_left hd he)
  · intro p hp
    obtain ⟨x,hx,e⟩ := live.2 p hp
    exact ⟨_,List.mem_map_of_mem hx,e⟩

end SunAdjust
end

-- SunWindow
section
namespace SunAdjust
open SunStart SunMiddle

set_option maxHeartbeats 1200000 in
def firstMask (K i : ℕ) (x : Cell) : Bool :=
  let H := x.p^x.a
  decide (¬x.u ∣ H ∧ (H < deviation K i → ¬x.u ∣ x.p*H))

set_option maxHeartbeats 1200000 in
def secondMask (K m j i : ℕ) (x : Cell) : Bool :=
  let H := x.p^x.a
  if i = j then
    decide (¬x.u ∣ m*H ∧ (H ≤ max j (K-j) → ¬x.u ∣ m*(x.p*H)))
  else
    decide (x.p^x.b ∣ m*gap i j ∧ ¬(x.u ∣ m*H ∧ x.u ∣ m*gap i j))

set_option maxHeartbeats 1200000 in
theorem gap_dvd {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (hj : a ∣ m*(r+j)) :
    a ∣ m*gap i j := by
  unfold gap
  rw [Nat.mul_add]
  apply dvd_add
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hi hj
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hj hi

set_option maxHeartbeats 1200000 in
theorem gap_back {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (d : a ∣ m*gap i j) :
    a ∣ m*(r+j) := by
  by_cases ord : i ≤ j
  · rw [show gap i j = j-i by unfold gap;omega] at d
    rw [show r+j = (r+i)+(j-i) by omega,Nat.mul_add]
    exact dvd_add hi d
  · rw [show gap i j = i-j by unfold gap;omega] at d
    rw [show r+i = (r+j)+(i-j) by omega,Nat.mul_add] at hi
    exact (Nat.dvd_add_iff_left d).mpr hi

variable {k r m y : ℕ} {J : ℕ → Fin k} {x : Cell} {i j : Fin k}

set_option maxHeartbeats 1200000 in
theorem first_ok (hr : 0 < r) (mx : Maxima r J)
    (pref : Pref r (deviation (k-1)) J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (r+i.val)) :
    firstMask (k-1) i.val x = true := by
  subst i
  obtain ⟨le,_,bad⟩ := cell
  exact decide_eq_true (And.intro
    (fun d => bad (dvd_trans d (gets_power hr prime mx le)))
    (fun b d => bad (dvd_trans d (center_more hr prime mx pref le b))))

set_option maxHeartbeats 1200000 in
theorem lower_at (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (m*(r+j.val))) :
    x.p^x.b ∣ m*gap i.val j.val := by
  have dd := cell.2.1
  apply gap_dvd _ dd
  apply (prime.pow_dvd_iff_le_factorization (Nat.mul_pos hm (Nat.add_pos_left hr i.val)).ne').mpr
  have hl := (prime.pow_dvd_iff_le_factorization (Nat.mul_pos hm (Nat.add_pos_left hr j.val)).ne').mp dd
  rw [Nat.factorization_mul hm.ne' (Nat.add_pos_left hr j.val).ne',Finsupp.add_apply] at hl
  rw [Nat.factorization_mul hm.ne' (Nat.add_pos_left hr i.val).ne',Finsupp.add_apply,← owner]
  exact hl.trans (Nat.add_le_add_left (mx x.p j) _)

set_option maxHeartbeats 1200000 in
theorem second_ok (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    (pref : Pref r (against j.val) J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (m*(r+j.val))) :
    secondMask (k-1) m j.val i.val x = true := by
  have all := lower_at hr hm mx prime owner cell
  subst i
  obtain ⟨le,_,bad⟩ := cell
  have hi := Nat.mul_dvd_mul_left m (gets_power hr prime mx le)
  unfold secondMask
  dsimp only
  split
  next eq =>
    have e := Fin.ext eq
    subst j
    exact decide_eq_true (And.intro (fun d => bad (dvd_trans d hi))
      (fun b d => bad (dvd_trans d (Nat.mul_dvd_mul_left m (against_more hr prime mx pref le b)))))
  next => exact decide_eq_true (And.intro all (fun t => bad (gap_back (t.1.trans hi) t.2)))

end SunAdjust
end

-- SunPrices
section
open Finset SunStart SunMiddle
namespace SunAdjust

set_option maxHeartbeats 1200000 in
def bill (k i w : ℕ) (xs : List Cell) (f : Cell → Bool) :=
  let A := i.factorial * (k-1-i).factorial
  let u := ((xs.filter f).map Cell.p).prod
  Nat.gcd A (u^w)

variable {k r m w y : ℕ} {J : ℕ → Fin k} {i j : Fin k} {xs : List Cell}

set_option maxHeartbeats 1200000 in
theorem price (state : State k y xs) (bound : (k-1).factorial < 2^w)
    {f : Cell → Bool} (adm : ∀ x ∈ xs, x.p.Prime → J x.p = i → f x = true) :
    payment J i ≤ bill k i.val w xs f := by
  let u := ((xs.filter f).map Cell.p).prod
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (u^w) (cap_pos i))
  apply Nat.dvd_gcd (pay_cap J i)
  by_cases z : u^w = 0
  · rw [z]
    exact dvd_zero _
  apply (Nat.factorization_le_iff_dvd (pay_pos J i).ne' z).mp
  intro p
  by_cases pr : p.Prime
  · by_cases d : p ∣ payment J i
    · obtain ⟨q,hq,dq⟩ := pr.prime.exists_mem_finset_dvd d
      obtain ⟨qprime,own⟩ := mem_filter.mp hq
      have eq : p = q := ((Nat.dvd_prime (Nat.prime_of_mem_primesBelow qprime)).mp
        (pr.dvd_of_dvd_pow dq)).resolve_left pr.ne_one
      subst q
      obtain ⟨x,hx,ex⟩ := state.2 p qprime
      have ok := adm x hx (by rwa [ex]) (by rwa [ex])
      have dp : p ∣ u := List.dvd_prod (List.mem_map.mpr
        ⟨x,List.mem_filter.mpr ⟨hx,ok⟩,ex⟩)
      have cap : p ^ (payment J i).factorization p ≤ (k-1).factorial := by
        apply Nat.le_of_dvd (Nat.factorial_pos _)
        exact (Nat.ordProj_dvd _ _).trans ((pay_cap J i).trans (cap_budget i))
      have lt : (payment J i).factorization p ≤ w := by
        by_contra! gt
        exact bound.not_ge (((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) gt.le).trans
          (Nat.pow_le_pow_left pr.two_le _)).trans cap)
      exact (pr.pow_dvd_iff_le_factorization z).mp
        ((Nat.pow_dvd_pow p lt).trans (pow_dvd_pow_of_dvd dp w))
    · have hz : (payment J i).factorization p = 0 := by
        by_contra ne
        have one := (pr.pow_dvd_iff_le_factorization (pay_pos J i).ne').mpr
          (show 1 ≤ (payment J i).factorization p from Nat.pos_of_ne_zero ne)
        rw [pow_one] at one
        exact d one
      simp [hz]
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]

set_option maxHeartbeats 1200000 in
def elsewhere (K m j : ℕ) (x : Cell) : Bool :=
  let Q := x.p^x.b
  decide (Q ≤ Nat.gcd Q m * max j (K-j))

set_option maxHeartbeats 1200000 in
theorem can_leave (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    {x : Cell} (prime : x.p.Prime) (owner : J x.p = i) (cell : x.good k (m*(r+j.val)))
    (ne : i ≠ j) : elsewhere (k-1) m j.val x = true := by
  have a := Nat.dvd_gcd_mul_iff_dvd_mul.mpr (lower_at hr hm mx prime owner cell)
  have pos : 0 < gap i.val j.val := by
    have t : i.val ≠ j.val := fun h => ne (Fin.ext h)
    unfold gap
    omega
  exact decide_eq_true (le_trans
    (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left m (pow_pos prime.pos _)) pos) a)
    (Nat.mul_le_mul_left _ (by unfold gap;omega)))

set_option maxHeartbeats 1200000 in
theorem size_bound (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    (state : State k (m*(r+j.val)) xs) :
    (owners J).card ≤ (xs.filter (elsewhere (k-1) m j.val)).length + 1 := by
  let ys := xs.filter (elsewhere (k-1) m j.val)
  have sub : owners J ⊆ insert j ((ys.map (fun x => J x.p)).toFinset) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    by_cases eq : J p = j
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨x,hx,e⟩ := state.2 p hp
    have pr : x.p.Prime := by rw [e];exact Nat.prime_of_mem_primesBelow hp
    have d := can_leave hr hm mx pr (by rw [e] : J x.p = J p) (state.1 x hx) eq
    exact mem_insert.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨hx,d⟩,congrArg J e⟩)))
  apply (card_le_card sub).trans
  apply (card_insert_le ..).trans
  simpa only [List.length_map] using Nat.add_le_add_right
    (List.toFinset_card_le (ys.map (fun x => J x.p))) 1

end SunAdjust
end

-- SunAnchor
section
namespace SunAdjust
open SunStart SunMiddle

def innerMask (K i : ℕ) (x : Cell) : Bool :=
  firstMask K i x &&
    decide (x.p = 3 → 9 ≤ i → i+9 ≤ K → ¬ x.u ∣ 27)

theorem both_sides {k r : ℕ} {J : ℕ → Fin k} {i : Fin k}
    (hr : 0 < r) (mx : Maxima r J) (owner : J 3 = i)
    (lo : 9 ≤ i.val) (hi : i.val+9 ≤ k-1) : 27 ∣ r+i.val := by
  have h3 : Nat.Prime 3 := by decide
  have hk := i.isLt
  have d : 9 ∣ r+i.val := by
    rw [← owner]
    exact gets_power (a:=2) hr h3 mx (by change 9 ≤ k;omega)
  have any (j : Fin k) (h : 27 ∣ r + j.val) : 27 ∣ r+i.val := by
    rw [← owner]
    exact gets_from (a:=3) hr h3 mx j h
  have one : 27 ∣ r+(i.val-9) ∨ 27 ∣ r+i.val ∨ 27 ∣ r+(i.val+9) := by omega
  rcases one with a|a|a
  · exact any ⟨i.val-9,by omega⟩ a
  · exact a
  · exact any ⟨i.val+9,by omega⟩ a

theorem inner_ok {k r : ℕ} {J : ℕ → Fin k} {x : Cell} {i : Fin k}
    (hr : 0 < r) (mx : Maxima r J)
    (pref : Pref r (deviation (k-1)) J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (r+i.val)) :
    innerMask (k-1) i.val x = true := by
  simp only [innerMask, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨first_ok hr mx pref prime owner cell, ?_⟩
  intro eq lo hi d
  rw [eq] at owner
  exact cell.2.2 (d.trans (both_sides hr mx owner lo hi))

end SunAdjust
end

-- Sun19Criterion
section
namespace SunMiddle
open SunBlock SunTotals

def Layout19 (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∀ {n r : ℕ} {fixed : List Row}, fixed.map Prod.fst = paid →
    0 < r → S ≤ (k-1).factorial →
    (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i) →
    Protected k r fixed →
    Centered (k-1) C Z fixed → Close (k-1) n r S W e → Block k n (SunExact.G k)

theorem chooseBlock19 {k n r S W e C Z : ℕ} {fixed : List Row}
    (hr : 0 < r) (small : S ≤ (k-1).factorial)
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ cap i)
    (guarded : Protected k r fixed)
    (center : Centered (k-1) C Z fixed) (near : Close (k-1) n r S W e)
    (layout : Layout19 k S W e C Z (fixed.map Prod.fst)) : Block k n (SunExact.G k) :=
  layout rfl hr small already guarded center near

end SunMiddle

namespace Sun19Criterion
open SunMiddle SunAffine

set_option maxHeartbeats 1800000 in
def fullMass (k C : ℕ) := C+k+2*3300

set_option maxHeartbeats 1800000 in
def fullSkew (k Z : ℕ) := Z+(k-1)*(k+2*3300)

set_option maxHeartbeats 1800000 in
def A (k W T e C Z lam twiceQ : ℕ) : Prop :=
  100*C + lam*T ≤ 100*T ∧
  100*(e*T+W*Z) + W*(100-twiceQ)*(k-1)*C ≤ W*(100-twiceQ)*(k-1)*T

set_option maxHeartbeats 1800000 in
def Local (k W T P lam twiceQ : ℕ) : Prop :=
  ∀ {e C Z : ℕ} {paid : List ℕ}, 0 < W →
    A k W T e (fullMass k C) (fullSkew k Z) lam twiceQ →
    paid.Nodup → (∀ i ∈ paid, i < k) → paid.length ≤ P →
    Layout19 k T W e C Z paid

set_option maxHeartbeats 1800000 in
theorem layout {k W T P e C Z lam twiceQ : ℕ} {paid : List ℕ}
    (hw : 0 < W) (h : A k W T e (fullMass k C) (fullSkew k Z) lam twiceQ)
    (cert : Local k W T P lam twiceQ)
    (nd : paid.Nodup) (bd : ∀ i ∈ paid, i<k) (few : paid.length ≤ P) :
    Layout19 k T W e C Z paid := cert hw h nd bd few

end Sun19Criterion
end

-- SunPolicy19
section
namespace SunAdjust19
open SunAdjust
open SunStart SunMiddle Sun19Criterion

set_option maxHeartbeats 1200000 in
structure Choice where
  m : ℕ
  d : ℕ
  P : ℕ
  l : ℕ
  q : ℕ
deriving DecidableEq

set_option maxHeartbeats 1200000 in
def Choice.slope (o : Choice) (S : ℕ) := o.m*(S/o.d)

set_option maxHeartbeats 1200000 in
structure Family where
  S : ℕ
  P : ℕ
  u : ℕ
  v : ℕ
  w : ℕ
  fields : List (ℕ × ℕ)
  baseL : ℕ
  baseQ : ℕ
  jobs : List Choice

set_option maxHeartbeats 1200000 in
def Family.stay (z : Family) : Choice := ⟨1,1,z.P,z.baseL,z.baseQ⟩

set_option maxHeartbeats 1200000 in
def Jobs (k : ℕ) (z : Family) : Prop :=
  ∀ j ∈ z.jobs, Local k j.m (j.slope z.S) j.P j.l j.q

set_option maxHeartbeats 1200000 in
def Safe (k : ℕ) (z : Family) : Prop :=
  3 ≤ k ∧ 0 < z.S ∧ z.S ≤ (k-1).factorial ∧
  SunTail.census k ≤ z.P ∧ (k-1).factorial < (z.u+1)*(z.u+1) ∧
  (k-1).factorial ≤ z.v*z.v*z.v ∧ (k-1).factorial < 2^z.w ∧
  initTest k z.fields = true ∧ z.stay ∈ z.jobs

set_option maxHeartbeats 1200000 in
instance (k : ℕ) (z : Family) : Decidable (Safe k z) := by unfold Safe;infer_instance

set_option maxHeartbeats 1200000 in
def Adequate (k : ℕ) (z : Family) (o : Choice) (e i c : ℕ) : Prop :=
  let E := z.u+z.P*z.v
  A k o.m (o.slope z.S) e (Sun19Criterion.fullMass k (c+E)) (Sun19Criterion.fullSkew k (deviation (k-1) i*c+(k-1)*E)) o.l o.q

set_option maxHeartbeats 1200000 in
instance (k : ℕ) (z : Family) (o : Choice) (e i c : ℕ) : Decidable (Adequate k z o e i c) := by
  unfold Adequate A
  dsimp only
  infer_instance

set_option maxHeartbeats 1200000 in
inductive Tree
  | keep
  | move (o : Choice) (j : ℕ)
  | test (p b : ℕ) (no yes : Tree)

set_option maxHeartbeats 1200000 in
def moveOK (k : ℕ) (z : Family) (i : ℕ) (xs : List Cell) (o : Choice) (j : ℕ) : Bool :=
  let e := shiftCost (k-1) i o.m o.d j
  let ys := xs.map (Cell.boost o.d)
  decide (0 < o.m ∧ 0 < o.d ∧ j < k ∧ o.d ∣ z.S ∧ o.m ∣ lows xs ∧
          o.slope z.S ≤ (k-1).factorial ∧ e < o.m*(k-1) ∧
          o ∈ z.jobs ∧ min z.P ((ys.filter (elsewhere (k-1) o.m j)).length+1) ≤ o.P) &&
    (List.range k).all (fun a => decide (Adequate k z o e a
      (bill k a z.w ys (secondMask (k-1) o.m j a))))

set_option maxHeartbeats 1200000 in
def testTree (k : ℕ) (z : Family) (i : ℕ) : Tree → List Cell → Bool
  | .keep, xs => decide (Adequate k z z.stay 1 i (bill k i z.w xs (innerMask (k-1) i)))
  | .move o j, xs => moveOK k z i xs o j
  | .test p b no yes, xs =>
      testTree k z i no (xs.map (refineCell p b false)) &&
      testTree k z i yes (xs.map (refineCell p b true))

variable {k n r c e : ℕ} {o : Choice} {z : Family} {J : ℕ → Fin k} {i : Fin k}

set_option maxHeartbeats 1200000 in
theorem use_site (safe : Safe k z) (jobs : Jobs k z) (hm : 0 < o.m) (hr : 0 < r)
    (lim : o.slope z.S ≤ (k-1).factorial) (near : Close (k-1) n r (o.slope z.S) o.m e)
    (mx : Maxima r J) (peak : Peak J i) (cost : payment J i ≤ c)
    (enough : Adequate k z o e i.val c) (job : o ∈ z.jobs) (size : (owners J).card ≤ o.P) :
    SunBlock.Block k n (SunExact.G k) := by
  obtain ⟨_,_,_,count,sq,cube,_⟩ := safe
  have cnt := (SunTail.census_ok k).trans count
  have ready := center peak cost cnt sq cube
  have nd := distinct J
  have valid : ∀ t ∈ (rows J).map Prod.fst, t < k := by
    intro t ht
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    exact all_lt J _ ha
  have length : ((rows J).map Prod.fst).length ≤ o.P := by
    rw [List.length_map,rows,List.length_map,Finset.length_toList]
    exact size
  have cert : Local k o.m (o.slope z.S) o.P o.l o.q := jobs _ job
  exact chooseBlock19 hr lim (fixed_goods J) (protected_rows mx) ready near
    (Sun19Criterion.layout hm enough cert nd valid length)

end SunAdjust19
end

-- SunJump19
section
namespace SunAdjust19
open SunAdjust
open SunStart SunMiddle

variable {k n r j : ℕ} {o : Choice} {z : Family} {J : ℕ → Fin k} {i : Fin k} {xs : List Cell}

set_option maxHeartbeats 1200000 in
theorem jump (safe : Safe k z) (jobs : Jobs k z) (hn : k.factorial ≤ n)
    (cp : Close (k-1) n r z.S 1 1) (live : State k (r+i.val) xs)
    (ok : moveOK k z i.val xs o j = true) :
    SunBlock.Block k n (SunExact.G k) := by
  simp only [moveOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hm,hd,hj,scale,div,lim,fit,valid,room⟩,steps⟩ := ok
  have separate := safe
  obtain ⟨hk,ps,_,count,_,_,large,_⟩ := separate
  have dv := dvd_mul_of_dvd_right (div.trans (lows_dvd live)) o.d
  have ps' : 0 < z.S / o.d := Nat.div_pos (Nat.le_of_dvd ps scale) hd
  have cp' : Close (k-1) n r (o.d*(z.S/o.d)) 1 1 := by rw [Nat.mul_div_cancel' scale]; exact cp
  have eq : k-1+1 = k := Nat.sub_add_cancel (by omega)
  have bound : (k-1+1)*(o.slope z.S) ≤ n := by
    apply (Nat.mul_le_mul_left _ lim).trans
    rw [← Nat.factorial_succ,eq]
    exact hn
  obtain ⟨t,ht,change,near⟩ := rationalBlock (S := z.S / o.d) bound cp' ps' hm dv fit
  let anchor : Fin k := ⟨j,hj⟩
  obtain ⟨H,mx,pref⟩ := prefer t (against anchor.val) (by omega : 0 < k)
  obtain ⟨a,peak⟩ := peak_exists H hk
  have adjusted := boost_live hd live
  rw [change] at adjusted
  have pay : payment H a ≤ bill k a.val z.w (xs.map (Cell.boost o.d)) (secondMask (k-1) o.m j a.val) :=
    price adjusted large fun x hx prime own =>
      second_ok ht hm mx pref prime own (adjusted.1 x hx)
  have few : (owners H).card ≤ o.P :=
    le_trans (le_min ((owner_exact H).trans ((SunTail.census_ok k).trans count))
      (size_bound (j:=anchor) ht hm mx adjusted)) room
  exact use_site safe jobs hm ht lim near mx peak pay
    (steps a.val (List.mem_range.mpr a.isLt)) valid few

set_option maxHeartbeats 1200000 in
theorem cover (safe : Safe k z) (jobs : Jobs k z) (hn : k.factorial ≤ n)
    (hr : 0 < r) (cp : Close (k-1) n r z.S 1 1)
    (mx : Maxima r J) (pref : Pref r (deviation (k-1)) J) (peak : Peak J i)
    (live : State k (r+i.val) xs) {T : Tree} (ok : testTree k z i.val T xs = true) :
    SunBlock.Block k n (SunExact.G k) := by
  induction T generalizing xs with
  | keep =>
    have h := safe
    obtain ⟨_,_,lim,count,_,_,large,_,job⟩ := h
    have pay : payment J i ≤ bill k i.val z.w xs (innerMask (k-1) i.val) :=
      price live large fun x hx prime own => inner_ok hr mx pref prime own (live.1 x hx)
    simp only [testTree,decide_eq_true_eq] at ok
    exact use_site (o := z.stay) safe jobs (by decide : 0 < 1) hr
      (by simpa [Family.stay, Choice.slope] using lim)
      (by simpa [Family.stay, Choice.slope] using cp) mx peak pay ok job
      ((owner_exact J).trans ((SunTail.census_ok k).trans count))
  | move o j => exact jump safe jobs hn cp live ok
  | test p b no yes left right =>
    simp only [testTree,Bool.and_eq_true] at ok
    cases h : decide (p^b ∣ r+i.val) with
    | false => exact left (down live p b false h.symm) ok.1
    | true => exact right (down live p b true h.symm) ok.2

set_option maxHeartbeats 1200000 in
def run (k : ℕ) (z : Family) : ℕ → List Tree → Bool
  | _, [] => true
  | a, T::ts => testTree k z a T (start z.fields) && run k z (a+1) ts

set_option maxHeartbeats 1200000 in
def Covered (k : ℕ) (z : Family) (a b : ℕ) : Prop :=
  ∀ i : ℕ, a ≤ i → i < b → ∃ t, testTree k z i t (start z.fields) = true

set_option maxHeartbeats 1200000 in
theorem run_ok {a : ℕ} {ts : List Tree} (h : run k z a ts = true) :
    Covered k z a (a+ts.length) := by
  induction ts generalizing a with
  | nil =>
    intro i hi low
    rw [List.length_nil] at low
    omega
  | cons t ts ih =>
    simp only [run,Bool.and_eq_true] at h
    intro i hi low
    rw [List.length_cons] at low
    rcases hi.eq_or_lt with rfl|more
    · exact ⟨t,h.1⟩
    · exact ih h.2 i more (by omega)

set_option maxHeartbeats 1200000 in
theorem combine {a b c : ℕ} (left : Covered k z a b) (right : Covered k z b c) :
    Covered k z a c := by
  intro i lo hi
  rcases lt_or_ge i b with e|e
  · exact left i lo e
  · exact right i e hi

set_option maxHeartbeats 1200000 in
theorem adjusted (safe : Safe k z) (jobs : Jobs k z) (checked : Covered k z 0 k) :
    SunExact.BlockAt k := by
  intro n hn
  have h := safe
  obtain ⟨hk,hs,lim,_,_,_,_,init,_⟩ := h
  obtain ⟨r,hr,cp⟩ := begin_at hk hn hs lim
  obtain ⟨J,mx,pref⟩ := prefer r (deviation (k-1)) (by omega : 0 < k)
  obtain ⟨i,peak⟩ := peak_exists J hk
  obtain ⟨T,test⟩ := checked i.val (Nat.zero_le _) i.isLt
  exact cover safe jobs hn hr cp mx pref peak (init_ok (Nat.add_pos_left hr _) init) test

end SunAdjust19
end

-- SunFamily19
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
def family19 : Family := ⟨1610612736,7,80014834,262144,53,[(2,4),(3,2),(5,1),(7,1),(11,1),(13,1),(17,1)],75,82,[⟨1,1,7,75,82⟩, ⟨2,1,6,60,76⟩, ⟨3,1,5,60,74⟩, ⟨4,1,5,60,74⟩, ⟨5,1,5,60,74⟩, ⟨6,1,5,60,74⟩, ⟨7,1,5,60,74⟩, ⟨8,1,5,60,74⟩, ⟨9,1,5,60,74⟩, ⟨11,1,5,60,74⟩, ⟨15,1,5,60,74⟩, ⟨16,1,5,60,74⟩, ⟨32,1,5,60,74⟩, ⟨48,1,4,75,63⟩, ⟨192,1,3,50,60⟩, ⟨3,2,6,60,76⟩, ⟨5,2,6,60,76⟩, ⟨4,3,6,60,76⟩, ⟨5,3,6,60,76⟩, ⟨7,3,6,60,76⟩, ⟨8,3,6,60,76⟩, ⟨10,3,5,60,74⟩, ⟨64,3,5,60,74⟩]⟩

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem safe19 : Safe 19 family19 := by decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
def Pass (i : ℕ) (xs : List Cell) : Prop :=
  ∃ t, testTree 19 family19 i t xs = true

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem branch {i : ℕ} {xs : List Cell} (p b : ℕ)
    (left : Pass i (xs.map (refineCell p b false)))
    (right : Pass i (xs.map (refineCell p b true))) : Pass i xs := by
  obtain ⟨t,ht⟩ := left
  obtain ⟨u,hu⟩ := right
  refine ⟨.test p b t u, ?_⟩
  simp only [testTree,ht,hu,Bool.and_self]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
theorem sole {i : ℕ} (a : Pass i (start family19.fields)) :
    Covered 19 family19 i (i+1) := by
  intro j l u
  have e : j = i := by omega
  exact e.symm ▸ a

end SunAdjust19
end

-- SunCase19P05
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5L := (start family19.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5L : Tree := .keep

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5L : Pass 5 x5L :=
  ⟨t5L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5R := (start family19.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RL := x5R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 7)))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 6) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 6) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RL : Pass 5 x5RL :=
  ⟨t5RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RR := x5R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRL := x5RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 6)))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 6))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 6)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRL : Pass 5 x5RRL :=
  ⟨t5RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRR := x5RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRL := x5RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 6)))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRRL : Pass 5 x5RRRL :=
  ⟨t5RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRR := x5RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRL := x5RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 8))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨16,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRRRL : Pass 5 x5RRRRL :=
  ⟨t5RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRR := x5RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRL := x5RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 8))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨32,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRRRRL : Pass 5 x5RRRRRL :=
  ⟨t5RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRR := x5RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRL := x5RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 8))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨64,3,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRRRRRL : Pass 5 x5RRRRRRL :=
  ⟨t5RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRR := x5RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRRL := x5RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 8))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRRRRRRL : Pass 5 x5RRRRRRRL :=
  ⟨t5RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRRR := x5RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRRRL := x5RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 8))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRRRRRRRL : Pass 5 x5RRRRRRRRL :=
  ⟨t5RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRRRR := x5RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRRRRL := x5RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 8))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRRRRRRRRL : Pass 5 x5RRRRRRRRRL :=
  ⟨t5RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRRRRR := x5RRRRRRRRR.map (refineCell 2 13 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRRRRRL := x5RRRRRRRRRR.map (refineCell 2 14 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 8))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRRRRRRRRRL : Pass 5 x5RRRRRRRRRRL :=
  ⟨t5RRRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x5RRRRRRRRRRR := x5RRRRRRRRRR.map (refineCell 2 14 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t5RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 8))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 8))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 5) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 5) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 6))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 8) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 8) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h5RRRRRRRRRRR : Pass 5 x5RRRRRRRRRRR :=
  ⟨t5RRRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked19_5 : Covered 19 family19 5 6 :=
  sole (branch 2 4 h5L (branch 2 5 h5RL (branch 2 6 h5RRL (branch 2 7 h5RRRL (branch 2 8 h5RRRRL (branch 2 9 h5RRRRRL (branch 2 10 h5RRRRRRL (branch 2 11 h5RRRRRRRL (branch 2 12 h5RRRRRRRRL (branch 2 13 h5RRRRRRRRRL (branch 2 14 h5RRRRRRRRRRL h5RRRRRRRRRRR)))))))))))

end SunAdjust19
end

-- SunCase19P06
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6L := (start family19.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6L : Tree := .keep

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6L : Pass 6 x6L :=
  ⟨t6L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6R := (start family19.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RL := x6R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,2,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 6)) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨8,3,6,60,76⟩ 9)) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 7) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RL : Pass 6 x6RL :=
  ⟨t6RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RR := x6R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRL := x6RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,2,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 6)) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RRL : Pass 6 x6RRL :=
  ⟨t6RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRR := x6RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRL := x6RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨4,3,6,60,76⟩ 7) (.move ⟨1,1,7,75,82⟩ 6)) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RRRL : Pass 6 x6RRRL :=
  ⟨t6RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRR := x6RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRL := x6RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RRRRL : Pass 6 x6RRRRL :=
  ⟨t6RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRR := x6RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRL := x6RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RRRRRL : Pass 6 x6RRRRRL :=
  ⟨t6RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRR := x6RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRRL := x6RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RRRRRRL : Pass 6 x6RRRRRRL :=
  ⟨t6RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRRR := x6RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRRRL := x6RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RRRRRRRL : Pass 6 x6RRRRRRRL :=
  ⟨t6RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRRRR := x6RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRRRRL := x6RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RRRRRRRRL : Pass 6 x6RRRRRRRRL :=
  ⟨t6RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRRRRR := x6RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRRRRRL := x6RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RRRRRRRRRL : Pass 6 x6RRRRRRRRRL :=
  ⟨t6RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x6RRRRRRRRRR := x6RRRRRRRRR.map (refineCell 2 13 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t6RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 6)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h6RRRRRRRRRR : Pass 6 x6RRRRRRRRRR :=
  ⟨t6RRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked19_6 : Covered 19 family19 6 7 :=
  sole (branch 2 4 h6L (branch 2 5 h6RL (branch 2 6 h6RRL (branch 2 7 h6RRRL (branch 2 8 h6RRRRL (branch 2 9 h6RRRRRL (branch 2 10 h6RRRRRRL (branch 2 11 h6RRRRRRRL (branch 2 12 h6RRRRRRRRL (branch 2 13 h6RRRRRRRRRL h6RRRRRRRRRR))))))))))

end SunAdjust19
end

-- SunCase19P07
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7L := (start family19.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7L : Tree := .keep

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7L : Pass 7 x7L :=
  ⟨t7L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7R := (start family19.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RL := x7R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨5,2,6,60,76⟩ 9))) (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RL : Pass 7 x7RL :=
  ⟨t7RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RR := x7R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRL := x7RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRL : Pass 7 x7RRL :=
  ⟨t7RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRR := x7RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRL := x7RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRRL : Pass 7 x7RRRL :=
  ⟨t7RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRR := x7RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRL := x7RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRRRL : Pass 7 x7RRRRL :=
  ⟨t7RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRR := x7RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRL := x7RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRRRRL : Pass 7 x7RRRRRL :=
  ⟨t7RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRR := x7RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRL := x7RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRRRRRL : Pass 7 x7RRRRRRL :=
  ⟨t7RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRR := x7RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRRL := x7RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRRRRRRL : Pass 7 x7RRRRRRRL :=
  ⟨t7RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRRR := x7RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRRRL := x7RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRRRRRRRL : Pass 7 x7RRRRRRRRL :=
  ⟨t7RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRRRR := x7RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRRRRL := x7RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRRRRRRRRL : Pass 7 x7RRRRRRRRRL :=
  ⟨t7RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRRRRR := x7RRRRRRRRR.map (refineCell 2 13 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRRRRRL := x7RRRRRRRRRR.map (refineCell 2 14 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRRRRRRRRRL : Pass 7 x7RRRRRRRRRRL :=
  ⟨t7RRRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x7RRRRRRRRRRR := x7RRRRRRRRRR.map (refineCell 2 14 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t7RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 7)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 7) (.move ⟨2,1,6,60,76⟩ 8))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 8) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h7RRRRRRRRRRR : Pass 7 x7RRRRRRRRRRR :=
  ⟨t7RRRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked19_7 : Covered 19 family19 7 8 :=
  sole (branch 2 4 h7L (branch 2 5 h7RL (branch 2 6 h7RRL (branch 2 7 h7RRRL (branch 2 8 h7RRRRL (branch 2 9 h7RRRRRL (branch 2 10 h7RRRRRRL (branch 2 11 h7RRRRRRRL (branch 2 12 h7RRRRRRRRL (branch 2 13 h7RRRRRRRRRL (branch 2 14 h7RRRRRRRRRRL h7RRRRRRRRRRR)))))))))))

end SunAdjust19
end

-- SunCase19P08
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8L := (start family19.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8L : Tree := .keep

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8L : Pass 8 x8L :=
  ⟨t8L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8R := (start family19.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RL := x8R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨2,1,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RL : Pass 8 x8RL :=
  ⟨t8RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RR := x8R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRL := x8RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨4,3,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RRL : Pass 8 x8RRL :=
  ⟨t8RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRR := x8RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRL := x8RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 8)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨8,3,6,60,76⟩ 7)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RRRL : Pass 8 x8RRRL :=
  ⟨t8RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRR := x8RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRL := x8RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RRRRL : Pass 8 x8RRRRL :=
  ⟨t8RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRR := x8RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRL := x8RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RRRRRL : Pass 8 x8RRRRRL :=
  ⟨t8RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRR := x8RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRRL := x8RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RRRRRRL : Pass 8 x8RRRRRRL :=
  ⟨t8RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRRR := x8RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRRRL := x8RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RRRRRRRL : Pass 8 x8RRRRRRRL :=
  ⟨t8RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRRRR := x8RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRRRRL := x8RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RRRRRRRRL : Pass 8 x8RRRRRRRRL :=
  ⟨t8RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRRRRR := x8RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRRRRRL := x8RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RRRRRRRRRL : Pass 8 x8RRRRRRRRRL :=
  ⟨t8RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x8RRRRRRRRRR := x8RRRRRRRRR.map (refineCell 2 13 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t8RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.move ⟨1,1,7,75,82⟩ 8)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 8) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 8) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h8RRRRRRRRRR : Pass 8 x8RRRRRRRRRR :=
  ⟨t8RRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked19_8 : Covered 19 family19 8 9 :=
  sole (branch 2 4 h8L (branch 2 5 h8RL (branch 2 6 h8RRL (branch 2 7 h8RRRL (branch 2 8 h8RRRRL (branch 2 9 h8RRRRRL (branch 2 10 h8RRRRRRL (branch 2 11 h8RRRRRRRL (branch 2 12 h8RRRRRRRRL (branch 2 13 h8RRRRRRRRRL h8RRRRRRRRRR))))))))))

end SunAdjust19
end

-- SunCase19P09
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9L := (start family19.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9L : Tree := .keep

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9L : Pass 9 x9L :=
  ⟨t9L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9R := (start family19.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RL := x9R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,3,6,60,76⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨4,3,6,60,76⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨4,3,6,60,76⟩ 9)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RL : Pass 9 x9RL :=
  ⟨t9RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RR := x9R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRL := x9RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨8,3,6,60,76⟩ 9))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨5,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.move ⟨8,3,6,60,76⟩ 9))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.move ⟨8,3,6,60,76⟩ 9)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRL : Pass 9 x9RRL :=
  ⟨t9RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRR := x9RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRL := x9RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨8,3,6,60,76⟩ 9)))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨8,3,6,60,76⟩ 9))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRRL : Pass 9 x9RRRL :=
  ⟨t9RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRR := x9RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRL := x9RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRRRL : Pass 9 x9RRRRL :=
  ⟨t9RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRR := x9RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRL := x9RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRRRRL : Pass 9 x9RRRRRL :=
  ⟨t9RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRR := x9RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRL := x9RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRRRRRL : Pass 9 x9RRRRRRL :=
  ⟨t9RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRR := x9RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRRL := x9RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRRRRRRL : Pass 9 x9RRRRRRRL :=
  ⟨t9RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRRR := x9RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRRRL := x9RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRRRRRRRL : Pass 9 x9RRRRRRRRL :=
  ⟨t9RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRRRR := x9RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRRRRL := x9RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRRRRRRRRL : Pass 9 x9RRRRRRRRRL :=
  ⟨t9RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRRRRR := x9RRRRRRRRR.map (refineCell 2 13 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRRRRRL := x9RRRRRRRRRR.map (refineCell 2 14 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRRRRRRRRRL : Pass 9 x9RRRRRRRRRRL :=
  ⟨t9RRRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x9RRRRRRRRRRR := x9RRRRRRRRRR.map (refineCell 2 14 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t9RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 .keep (.test 3 3 .keep (.test 3 4 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨4,1,5,60,74⟩ 8))) (.move ⟨3,2,6,60,76⟩ 8))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.test 7 1 .keep (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 5 2 (.test 7 1 (.move ⟨1,1,7,75,82⟩ 9) (.test 7 2 (.move ⟨1,1,7,75,82⟩ 9) (.move ⟨3,1,5,60,74⟩ 8))) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h9RRRRRRRRRRR : Pass 9 x9RRRRRRRRRRR :=
  ⟨t9RRRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked19_9 : Covered 19 family19 9 10 :=
  sole (branch 2 4 h9L (branch 2 5 h9RL (branch 2 6 h9RRL (branch 2 7 h9RRRL (branch 2 8 h9RRRRL (branch 2 9 h9RRRRRL (branch 2 10 h9RRRRRRL (branch 2 11 h9RRRRRRRL (branch 2 12 h9RRRRRRRRL (branch 2 13 h9RRRRRRRRRL (branch 2 14 h9RRRRRRRRRRL h9RRRRRRRRRRR)))))))))))

end SunAdjust19
end

-- SunCase19P10
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10L := (start family19.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10L : Tree := .keep

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10L : Pass 10 x10L :=
  ⟨t10L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10R := (start family19.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RL := x10R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RL : Pass 10 x10RL :=
  ⟨t10RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RR := x10R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRL := x10RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RRL : Pass 10 x10RRL :=
  ⟨t10RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRR := x10RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRL := x10RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RRRL : Pass 10 x10RRRL :=
  ⟨t10RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRR := x10RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRL := x10RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RRRRL : Pass 10 x10RRRRL :=
  ⟨t10RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRR := x10RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRL := x10RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RRRRRL : Pass 10 x10RRRRRL :=
  ⟨t10RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRR := x10RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRRL := x10RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RRRRRRL : Pass 10 x10RRRRRRL :=
  ⟨t10RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRRR := x10RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRRRL := x10RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RRRRRRRL : Pass 10 x10RRRRRRRL :=
  ⟨t10RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRRRR := x10RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRRRRL := x10RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RRRRRRRRL : Pass 10 x10RRRRRRRRL :=
  ⟨t10RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRRRRR := x10RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRRRRRL := x10RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RRRRRRRRRL : Pass 10 x10RRRRRRRRRL :=
  ⟨t10RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x10RRRRRRRRRR := x10RRRRRRRRR.map (refineCell 2 13 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t10RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 10)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h10RRRRRRRRRR : Pass 10 x10RRRRRRRRRR :=
  ⟨t10RRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked19_10 : Covered 19 family19 10 11 :=
  sole (branch 2 4 h10L (branch 2 5 h10RL (branch 2 6 h10RRL (branch 2 7 h10RRRL (branch 2 8 h10RRRRL (branch 2 9 h10RRRRRL (branch 2 10 h10RRRRRRL (branch 2 11 h10RRRRRRRL (branch 2 12 h10RRRRRRRRL (branch 2 13 h10RRRRRRRRRL h10RRRRRRRRRR))))))))))

end SunAdjust19
end

-- SunCase19P11
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11L := (start family19.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11L : Tree := .keep

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11L : Pass 11 x11L :=
  ⟨t11L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11R := (start family19.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RL := x11R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨5,2,6,60,76⟩ 9))) (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RL : Pass 11 x11RL :=
  ⟨t11RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RR := x11R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRL := x11RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRL : Pass 11 x11RRL :=
  ⟨t11RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRR := x11RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRL := x11RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.test 7 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRRL : Pass 11 x11RRRL :=
  ⟨t11RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRR := x11RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRL := x11RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨16,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRRRL : Pass 11 x11RRRRL :=
  ⟨t11RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRR := x11RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRL := x11RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨32,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRRRRL : Pass 11 x11RRRRRL :=
  ⟨t11RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRR := x11RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRL := x11RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨64,3,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRRRRRL : Pass 11 x11RRRRRRL :=
  ⟨t11RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRR := x11RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRRL := x11RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRRRRRRL : Pass 11 x11RRRRRRRL :=
  ⟨t11RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRRR := x11RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRRRL := x11RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRRRRRRRL : Pass 11 x11RRRRRRRRL :=
  ⟨t11RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRRRR := x11RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRRRRL := x11RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRRRRRRRRL : Pass 11 x11RRRRRRRRRL :=
  ⟨t11RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRRRRR := x11RRRRRRRRR.map (refineCell 2 13 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRRRRRL := x11RRRRRRRRRR.map (refineCell 2 14 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRRRRRRRRRL : Pass 11 x11RRRRRRRRRRL :=
  ⟨t11RRRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x11RRRRRRRRRRR := x11RRRRRRRRRR.map (refineCell 2 14 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t11RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 (.test 7 1 .keep (.test 7 2 (.test 11 1 .keep (.move ⟨1,1,7,75,82⟩ 11)) (.move ⟨2,1,6,60,76⟩ 9))) (.move ⟨2,1,6,60,76⟩ 9))) (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 11) (.move ⟨2,1,6,60,76⟩ 10))) (.test 3 4 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 10))) (.test 3 5 (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨2,1,6,60,76⟩ 10) (.test 5 2 (.move ⟨2,1,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 9) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 9) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 7) (.move ⟨192,1,3,50,60⟩ 9)))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h11RRRRRRRRRRR : Pass 11 x11RRRRRRRRRRR :=
  ⟨t11RRRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked19_11 : Covered 19 family19 11 12 :=
  sole (branch 2 4 h11L (branch 2 5 h11RL (branch 2 6 h11RRL (branch 2 7 h11RRRL (branch 2 8 h11RRRRL (branch 2 9 h11RRRRRL (branch 2 10 h11RRRRRRL (branch 2 11 h11RRRRRRRL (branch 2 12 h11RRRRRRRRL (branch 2 13 h11RRRRRRRRRL (branch 2 14 h11RRRRRRRRRRL h11RRRRRRRRRRR)))))))))))

end SunAdjust19
end

-- SunCase19P12
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12L := (start family19.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12L : Tree := .keep

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12L : Pass 12 x12L :=
  ⟨t12L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12R := (start family19.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RL := x12R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,2,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 12)) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨8,3,6,60,76⟩ 9)) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RL : Pass 12 x12RL :=
  ⟨t12RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RR := x12R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRL := x12RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.move ⟨3,2,6,60,76⟩ 10)) (.move ⟨1,1,7,75,82⟩ 12)) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RRL : Pass 12 x12RRL :=
  ⟨t12RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRR := x12RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRL := x12RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.test 7 1 (.move ⟨4,3,6,60,76⟩ 11) (.move ⟨1,1,7,75,82⟩ 12)) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RRRL : Pass 12 x12RRRL :=
  ⟨t12RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRR := x12RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRL := x12RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨16,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RRRRL : Pass 12 x12RRRRL :=
  ⟨t12RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRR := x12RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRL := x12RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨32,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RRRRRL : Pass 12 x12RRRRRL :=
  ⟨t12RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRR := x12RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRRL := x12RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨64,3,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RRRRRRL : Pass 12 x12RRRRRRL :=
  ⟨t12RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRRR := x12RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRRRL := x12RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RRRRRRRL : Pass 12 x12RRRRRRRL :=
  ⟨t12RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRRRR := x12RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRRRRL := x12RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RRRRRRRRL : Pass 12 x12RRRRRRRRL :=
  ⟨t12RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRRRRR := x12RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRRRRRL := x12RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RRRRRRRRRL : Tree := (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RRRRRRRRRL : Pass 12 x12RRRRRRRRRL :=
  ⟨t12RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x12RRRRRRRRRR := x12RRRRRRRRR.map (refineCell 2 13 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t12RRRRRRRRRR : Tree := (.test 2 14 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 2 15 (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 .keep (.test 3 3 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.move ⟨1,1,7,75,82⟩ 12)) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h12RRRRRRRRRR : Pass 12 x12RRRRRRRRRR :=
  ⟨t12RRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked19_12 : Covered 19 family19 12 13 :=
  sole (branch 2 4 h12L (branch 2 5 h12RL (branch 2 6 h12RRL (branch 2 7 h12RRRL (branch 2 8 h12RRRRL (branch 2 9 h12RRRRRL (branch 2 10 h12RRRRRRL (branch 2 11 h12RRRRRRRL (branch 2 12 h12RRRRRRRRL (branch 2 13 h12RRRRRRRRRL h12RRRRRRRRRR))))))))))

end SunAdjust19
end

-- SunCase19P13
section
namespace SunAdjust19
open SunAdjust

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13L := (start family19.fields).map (refineCell 2 4 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13L : Tree := .keep

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13L : Pass 13 x13L :=
  ⟨t13L, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13R := (start family19.fields).map (refineCell 2 4 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RL := x13R.map (refineCell 2 5 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨7,3,6,60,76⟩ 11)))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨3,2,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.test 11 1 .keep (.test 11 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 12) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨3,2,6,60,76⟩ 12) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨2,1,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RL : Pass 13 x13RL :=
  ⟨t13RL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RR := x13R.map (refineCell 2 5 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRL := x13RR.map (refineCell 2 6 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 10)))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 12))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨4,3,6,60,76⟩ 12)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRL : Pass 13 x13RRL :=
  ⟨t13RRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRR := x13RR.map (refineCell 2 6 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRL := x13RRR.map (refineCell 2 7 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.test 7 1 .keep (.move ⟨2,1,6,60,76⟩ 10)))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11))) (.test 5 1 (.test 7 1 (.move ⟨2,1,6,60,76⟩ 11) (.move ⟨7,3,6,60,76⟩ 10)) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨8,3,6,60,76⟩ 11)))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRRL : Pass 13 x13RRRL :=
  ⟨t13RRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRR := x13RRR.map (refineCell 2 7 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRL := x13RRRR.map (refineCell 2 8 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨16,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRRRL : Pass 13 x13RRRRL :=
  ⟨t13RRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRR := x13RRRR.map (refineCell 2 8 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRL := x13RRRRR.map (refineCell 2 9 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨32,1,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRRRRL : Pass 13 x13RRRRRL :=
  ⟨t13RRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRR := x13RRRRR.map (refineCell 2 9 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRL := x13RRRRRR.map (refineCell 2 10 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨64,3,5,60,74⟩ 9)))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRRRRRL : Pass 13 x13RRRRRRL :=
  ⟨t13RRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRR := x13RRRRRR.map (refineCell 2 10 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRRL := x13RRRRRRR.map (refineCell 2 11 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRRRRRRL : Pass 13 x13RRRRRRRL :=
  ⟨t13RRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRRR := x13RRRRRRR.map (refineCell 2 11 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRRRL := x13RRRRRRRR.map (refineCell 2 12 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRRRRRRRL : Pass 13 x13RRRRRRRRL :=
  ⟨t13RRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRRRR := x13RRRRRRRR.map (refineCell 2 12 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRRRRL := x13RRRRRRRRR.map (refineCell 2 13 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRRRRRRRRL : Pass 13 x13RRRRRRRRRL :=
  ⟨t13RRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRRRRR := x13RRRRRRRRR.map (refineCell 2 13 true)
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRRRRRL := x13RRRRRRRRRR.map (refineCell 2 14 false)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRRRRRRRRRL : Tree := (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRRRRRRRRRL : Pass 13 x13RRRRRRRRRRL :=
  ⟨t13RRRRRRRRRRL, by decide +kernel⟩
set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def x13RRRRRRRRRRR := x13RRRRRRRRRR.map (refineCell 2 14 true)

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private def t13RRRRRRRRRRR : Tree := (.test 2 15 (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9)))))))))) (.test 3 2 (.test 5 1 .keep (.test 5 2 .keep (.move ⟨8,3,6,60,76⟩ 11))) (.test 3 3 (.test 5 1 (.move ⟨1,1,7,75,82⟩ 13) (.test 5 2 (.move ⟨1,1,7,75,82⟩ 13) (.move ⟨2,1,6,60,76⟩ 11))) (.test 3 4 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.move ⟨3,2,6,60,76⟩ 12))) (.test 3 5 (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.move ⟨9,1,5,60,74⟩ 9))))) (.test 5 1 (.move ⟨8,3,6,60,76⟩ 10) (.test 5 2 (.move ⟨5,2,6,60,76⟩ 10) (.test 7 1 (.move ⟨6,1,5,60,74⟩ 10) (.test 7 2 (.move ⟨6,1,5,60,74⟩ 10) (.test 11 1 (.move ⟨48,1,4,75,63⟩ 11) (.move ⟨192,1,3,50,60⟩ 9)))))))))))

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
private theorem h13RRRRRRRRRRR : Pass 13 x13RRRRRRRRRRR :=
  ⟨t13RRRRRRRRRRR, by decide +kernel⟩

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 14000 in
theorem checked19_13 : Covered 19 family19 13 14 :=
  sole (branch 2 4 h13L (branch 2 5 h13RL (branch 2 6 h13RRL (branch 2 7 h13RRRL (branch 2 8 h13RRRRL (branch 2 9 h13RRRRRL (branch 2 10 h13RRRRRRL (branch 2 11 h13RRRRRRRL (branch 2 12 h13RRRRRRRRL (branch 2 13 h13RRRRRRRRRL (branch 2 14 h13RRRRRRRRRRL h13RRRRRRRRRRR)))))))))))

end SunAdjust19
end

-- SunMasks19
section
namespace SunPack

def plan19 : Plan :=
  ⟨⟨2540624486400,1866,
    0x1000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000200000000040000000000000000000000000000000000000000000010000000000000000000000000100000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000200100000000000000000000000000000000000000000000000000000008000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000000000000008000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000800000000000000000000010000000000001000000000000000000040000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000010000000000000000000000000000000000000000000000000001000000000000000000000000000000004000001000000000000000000000000000000000000000000000000000000000000000010000000000001000000000000100000000000000000000000000000000000000000000040000000000000000000000000000200000000000000000000000000000000000000200000000000000010000000000000000000000000000000040000000000000000001000000000000000000000000000000000000000000000000000000000040000000000000000001000000000000000000000000000000000002000000000000000000000000000010000000000001000000000000000000000000000008000000000000000000000100000000000000008000000000000000000000000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000100000000000000000000000001000000000000000000000000000008000000000000000000000000000000000000000000000001000000000000000000000000000000004000001000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000008000000001000000000000000000000000010000000000000000000000000000000040000000000000000000000000000000000000040000010000000000000000000000000000000000000000000000002000000000000000100000000000000000000000001000000000000100000000000000000000000001000000000000000000000000000008000000000000000000000000000000000000000000000001000000000200000000040000000000000000000000000000000100000000000000000000000000000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000000000000020000000000000000000000000000000000040000000000000000000000000000000000000000000000008000000001000000000000000000000000000000000000001000000000000000000000000010000000000000000000000200000000000000000000000000001000800000000000000000000000000000000001000000000000000000040000000000000000000000000400000000000000000000000000000001000000000000100000000000000008000000000000000000000100000000000010000000000000000000000000000000000000000000000000001000000000000000000040000000000000000000000000400000000000000000000000000000001000000000000000000000000010000000000000000000000200000000000000000008000000001000000000000000000040000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000004000001000000000200000000000000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000000000000000200100000000000000000000000001000000000000000080040000000000000000000000000000000100000040000010000000000000000000000200000000000000000000000000000000000000000100000000000000008000000001000000000000000000000000000008000000001000000000000000000000000000000004000001000000000000000000000000010000000000000000000000000000000040000000000000000001000000000000000000000000010000000000001000000000000000000000000000000000000001000000000000000080040000000000000000000000000000200000000000000000000000000001000000000000100000000000000008000000000000000000200100000000000000000000000000000000400000000000040000010000000000001000000000000000000000000000000000000001000000000200000000000000010000000000000000000000000100000040000000000000000001000000000000000000000000000008000000000000000000000000000040000000000000000001000000000000100000000000000000000000001000000000000000000040000000008000000000000800000000000000040000010000000000000000000400000100000000000000000000000001000000000200000000000020000000000000001000000000000100000000000000000000000001000000000200000000000000010000000000001000000000000000000040000000000000002001000000000000000000040000000000004000000000000000000000000000000010000000000001000000000200000000000000010008004000000000000000000000000000000010000000000001000000000000000000040000000000000002001000000000000100000000000000008000000001000000000000100000040000000000000000001000000000200000000000000000000000000001000000400000000000000000010000000000000000800000200100000040000000000000000001000000000000100000000000010008000000001000000000000000000000000000008000000001000000400000000000040000000008000000000000000000200100000000020010000000000001000000000000000000040000010000000000001000000000000100000040000000008000000001000000000200000080000000000000004000001000000000000100080000000000000004000001000000000200000000040000010000000000001000000400200000000040000000000000000001000800000000100000000000010008000000001000000400000100000040000000000000000001000800000200000000000000010000004000001000000000200100000040000010008000000001000000000000000080040000010000000002001000000000200100000040020000008000000001000000400000100000040020010008000000001000000000000100080040000010008004000001000000000200100000040000010008000000001000800400200100000040000010008004002001000000400200100000040020010008004002001000800400200100080040020010008004002000,
    0x20010008004002001000800400200100080040020010008004002001000000400200100000040020010008004000001000000400200100080040000000008004000001000000400200000000040000010008004000001000800400000000000040000000008004002001000000400000100000040000000008000002001000000400200000000040020000000004000001000800000000000000040000000008004000001000000400200000000040000010000004000000000000000200000080040000000000000000001000000400000100000040000000008004000000000000400000000080040000000000000000001000000000200100000040000000000004000001000000000200000000040000010000000000000000800400000000000040000010000000000000000800000200000000040000000008000000001000000400000000000040000000000004000001000000000000000000040000000000004002000000000400200000000000000000008000000001000000000000100000040000000008000000000000000000000000000040000000008004000000000000400000000000040000000000000000001000000400200000080000000000000004000000000000000000100000040000000000000000000000000000200000000040000000000000000001000000400000000000040000000008000000000000000400000000000040020000000000000001000000000000000000040000000000004000000000000000000000000000000010008004000000000000000200000000040000000000004000000000000000000000000000000010000000000001000000000000000000040020000000000000001000000000000000000040000000000004000000000000000200000000040000000000000000000000000400000000000040000000000000002000000000000200000000040000000000000000000000000400000100000000000000000004000001000000000000000080000000000008000000001000000000000000000040000000000000000000000000400000000000040000000000000000001000000000000000000000000000008000000000000000000000000000040000000000000000001000000400000000000000000000000004000000000000000200000000040000000000000000000000000000000000000040000000000004000001000000000000100000000000000000000000000000000400200000000000000000008000000000000000400000000000040000000000000000000000000000200000000000000000000000000001000800000000000000040000000000000000000000000000000000000040000000000004000000000000000000000000040000000000000000001000000000000000000000000000000004000000000000000000000000040000010000000000000000000000000000000040000000008000000000000000000000000000040000000008000000000000000400000000000000000000000000000000000000000200000000000000000000004000001000000400000000000000000000000000000001000800000000000000040000000000000000000000000400200000000000000000000000000000000000000000000000000000000000004000000000000000000000000040000000000000000000000000000200000000040000010000000000000000000000000000000040000000000000000000000000000000000000040000000000000000000000000400000000000000000000000000000001000000000000000000040000000008000000000000000000200000000000000000000004000000000000000000000000040000000000000000000000000000000100000000000000000000000001000000000000000000040000000000000000000000000000000000000000000000000004000000000000400000000000000000000008000000000000000400000000000040000000000000000000000000000000100000000000000000000000001000000000000000000040000000000000000000000000000000000080040000000000000000000000000000200000000000000000000004000000000000000000000000040000000000000000000000000000000000000040000000008000000000000000000000000000000000000000000000001000000000000000000000000000000000002000000000000000000000040000000000000000000000000000000000000040000000000004000000000000000000000000000000000000000000000000000400000000000000000000000000000001000000000200000000040000000000000000000000000000000000000000000000008000000000000000000000000000040000000000000000000000000400000000000040000000000000000000000000400000000000000020000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000001000000000000000000000000000000004000000000000000000000000040000000008000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000040000010000000000000000000000000000000040000000000000000000000000000000000000000000000008000000000000000000000000000040000000000000000000000000400000000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000000000000000000000000000000000008000000000000000400000000000000000000008000000000000000000000000000040000000000004000000000000000000000000000020000000000000000000000000000000000040000000000000000001000000000000000000000000000000000000000000000000000000000040000000000000000001000000000000000000000000000000004000000000000000200000000000000000000000000000000000000200000000000000000000000000001000000000000000000000000000000000000000000000400000000000040000000000004000000000000000000000000000000000000000000000000000000000000000040000010000000000000000000000000000000040000000000000000000000000000000000000000000000000004000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200000000000000000000000000000000000400000000000000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000001000000000000000000040000000000004000000000000000000000080000000000000000000000000000000000000000040000000000000000000000000000000000000000000000008000000000000000000000000000040000000000000000000000000000000000000000000000000004000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000040000000008000000000000000000000000000000000000000000000000000000400200000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000400000000000000000000000004000000000000000000000000000000000000000000001000000000200000000000000000000004000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000000000000000040000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000,
    0x7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff⟩,
  128,3300,37,2,17,12680,
  0x1000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

end SunPack
end

-- SunGood19
section
namespace SunPack

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem good19 : Good plan19 := ofMaskCheck (by decide +kernel)

end SunPack
end

-- Sun19Bridge
section
namespace SunAt19
open SunPack SunFour SunTerminal SunMiddle SunAffine SunBlock SunTotals

set_option maxHeartbeats 1800000 in
def cutoff19 (k D₀ : ℕ) : ℕ := (plan19.U-plan19.L-2)*D₀/(k-1)

set_option maxHeartbeats 1800000 in
def terminal19 (k p D D₀ : ℕ) : Endgame :=
  baseline plan19.d.F (k-1) p D plan19.L plan19.U (cutoff19 k D₀)

set_option maxHeartbeats 1800000 in
def Table : Prop :=
  ∀ D a b : ℕ, 256 ≤ a+b → a+b < 3430 → 0 < D → 2 ≤ D → D ≤ 17 → D ≤ 256 →
    128 ≤ a → a ≤ 3300 → 128 ≤ b → b ≤ 3300 → a+b ≤ 3429 →
    (a+b-260)*D ≤ 12680 → ∀ h : ℤ, -(D : ℤ) ≤ 2*h → 2*h ≤ D →
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ 2540624486400) ∧ (0 < x ∧ x ∣ 2540624486400) ∧
      (0 < v ∧ v ∣ 2540624486400) ∧ (0 < y ∧ y ∣ 2540624486400) ∧ u+x+v+y = a+b ∧
      ((D*(v+y)+x+y : ℕ) : ℤ) = ((D*b+(a+b)/2 : ℕ) : ℤ)+h

set_option maxHeartbeats 1800000 in
structure Room (k p D D₀ : ℕ) : Prop where
  length : k = 19
  room : p+D+1 ≤ k-1
  start : plan19.lo ≤ D₀
  ordered : D₀ ≤ D
  bound : D₀ ≤ 4
  limit : D ≤ plan19.hi

set_option maxHeartbeats 1800000 in
private theorem constants :
    let z := plan19
    2 ≤ z.lo ∧ z.hi ≤ 2*z.L ∧ z.L+2 ≤ z.U ∧ (z.U-z.L-2)*4 ≤ z.budget := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem certified19 {k p D D₀ : ℕ} (ran : Table) (s : Room k p D D₀) :
    Ready (terminal19 k p D D₀) (k-1) ∧ Local (terminal19 k p D D₀) := by
  let z := plan19
  let N := cutoff19 k D₀
  obtain ⟨lo,hi,wide,bud⟩ := constants
  have hd : 2 ≤ D := lo.trans (s.start.trans s.ordered)
  have limit : (k-1)*N ≤ (z.U-z.L-2)*D₀ := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have cost : (k-1)*N ≤ z.budget :=
    limit.trans ((Nat.mul_le_mul_left _ s.bound).trans bud)
  have cut : (z.L+2)*D+(k-1)*N ≤ z.U*D := by
    have t := limit.trans (Nat.mul_le_mul_left _ s.ordered)
    have eq : (z.L+2)*D+(z.U-z.L-2)*D = z.U*D := by
      rw [← Nat.add_mul,show z.L+2+(z.U-z.L-2)=z.U by change z.L+2 ≤ z.U at wide; omega]
    exact (Nat.add_le_add_left t _).trans eq.le
  refine ⟨ready hd s.room cut,?_⟩
  intro a b alo ahi blo bhi total h hn hp
  have env := envelope (F := z.d.F) (U := z.U) (L := z.L) (N := N) hd s.room
  have scaled : (a+b)*D < (2*z.L+4)*D+(k-1)*N :=
    (Nat.mul_le_mul_right D total).trans_lt env
  have size : a+b ≤ z.L+z.U+1 := by
    by_contra! bad
    have e := Nat.mul_le_mul_right D (show z.L+z.U+2 ≤ a+b by omega)
    linarith only [e,scaled,cut]
  have cash : (a+b-(2*z.L+4))*D ≤ z.budget := by
    rw [Nat.sub_mul]
    omega
  change 128 ≤ a at alo
  change 128 ≤ b at blo
  change a+b ≤ 3429 at size
  exact ran D a b (by omega) (by omega) (by omega) hd s.limit (s.limit.trans hi)
    alo ahi blo bhi size cash h hn hp

private theorem divisibility {k p D D₀ : ℕ} {ts : List Move}
    (s : Room k p D D₀) (free : Free k ts) :
    ∀ b ∈ slots (terminal19 k p D D₀) ts, ∀ i : Fin k, i.val=b.site →
      b.modulus ∣ Nat.lcm (SunExact.G k) (cap i) := by
  have f : (terminal19 k p D D₀).F ∣ SunExact.G k  := by
    have eq := s.length
    subst k
    change plan19.d.F ∣ SunExact.G 19
    decide +kernel
  induction ts with
  | nil =>
    intro b hb i _
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl <;> exact f.trans (Nat.dvd_lcm_left _ _)
  | cons t ts ih =>
    obtain ⟨x,y⟩ := free t List.mem_cons_self
    intro b hb i eq
    simp only [slots,List.mem_cons] at hb
    rcases hb with rfl | rfl | ht
    · exact x i eq
    · exact y i eq
    · exact ih (fun u hu => free u (List.mem_cons_of_mem _ hu)) b ht i eq

set_option maxHeartbeats 1800000 in
def Prepared (k S W e C Z : ℕ) (paid : List ℕ) : Prop :=
  ∃ p D D₀ : ℕ, ∃ us : List ℕ, ∃ a : Region, ∃ ts : List Move,
    let f := terminal19 k p D D₀
    Room k p D D₀ ∧
    (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k) ∧
    Free k ts ∧ Start a (k-1) S (Sun19Criterion.fullMass k C) (Sun19Criterion.fullSkew k Z) W e ∧
    Valid (k-1) f a ts

set_option maxHeartbeats 1800000 in
private theorem plus (xs ys : List Row) :
    mass (xs++ys) = mass xs + mass ys ∧ moment (xs++ys) = moment xs + moment ys := by
  induction xs with
  | nil => simp [mass,moment]
  | cons u xs ih =>
    obtain ⟨i,x⟩ := u
    simp [mass,moment,ih.1,ih.2,Nat.add_assoc]

set_option maxHeartbeats 1800000 in
private theorem ordinary {xs : List Row} {K : ℕ}
    (ok : ∀ r ∈ xs, r.1 ≤ K ∧ r.2 ≤ 1) :
    mass xs ≤ xs.length ∧ moment xs ≤ K*mass xs := by
  induction xs with
  | nil => simp [mass,moment]
  | cons r xs ih =>
    obtain ⟨i,x⟩ := r
    have li : i ≤ K := (ok _ List.mem_cons_self).1
    have lx : x ≤ 1 := (ok _ List.mem_cons_self).2
    obtain ⟨m,b⟩ := ih (fun r h => ok r (List.mem_cons_of_mem _ h))
    simp only [mass,moment,List.length_cons,Nat.mul_add]
    exact ⟨by omega,Nat.add_le_add (Nat.mul_le_mul_right _ li) b⟩

set_option maxHeartbeats 1800000 in
private theorem baseFacts (f : Endgame) (ts : List Move) :
    (base (slots f ts)).map Prod.fst = (slots f ts).map Slot.site ∧
    ∀ r ∈ base (slots f ts), r.2 ≤ 1 := by
  induction ts with
  | nil => simp [slots,base]
  | cons t ts ih =>
    refine ⟨by simp [slots,base,ih.1],?_⟩
    intro r hr
    simp only [slots,base,List.mem_cons] at hr
    rcases hr with rfl|rfl|h
    · exact le_rfl
    · exact le_rfl
    · exact ih.2 r h

set_option maxHeartbeats 1800000 in
private theorem onesSites (us : List ℕ) : (ones us).map Prod.fst = us := by
  simp [ones,List.map_map,Function.comp_def]

set_option maxHeartbeats 1800000 in
private theorem extraBounds {k : ℕ} {paid us : List ℕ} {f : Endgame} {ts : List Move}
    (perm : (paid ++ us ++ (slots f ts).map Slot.site).Perm (List.range k)) :
    mass (extras us f ts) ≤ k ∧ moment (extras us f ts) ≤ (k-1)*mass (extras us f ts) := by
  have p : (paid ++ (extras us f ts).map Prod.fst).Perm (List.range k) := by
    rw [extras,List.map_append,onesSites,(baseFacts f ts).1,← List.append_assoc]
    exact perm
  have l := p.length_eq
  simp only [List.length_append,List.length_map,List.length_range] at l
  have ok : ∀ r ∈ extras us f ts, r.1 ≤ k-1 ∧ r.2 ≤ 1 := by
    intro r hr
    have rm := p.mem_iff.mp (List.mem_append_right paid (List.mem_map.mpr ⟨r,hr,rfl⟩))
    have h : r.1 < k := List.mem_range.mp rm
    refine ⟨by omega,?_⟩
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact le_rfl
    · exact (baseFacts f ts).2 r h
  obtain ⟨m,b⟩ := ordinary ok
  exact ⟨m.trans (by omega),b⟩

set_option maxHeartbeats 1800000 in
private theorem addBudget {k C Z u v T Y m j : ℕ}
    (paid : m ≤ C) (b₁ : 2*j ≤ (k-1)*m+Z) (b₂ : (k-1)*m ≤ 2*j+Z)
    (base₁ : u ≤ k) (base₂ : v ≤ (k-1)*u)
    (end₁ : T ≤ 2*3300) (end₂ : Y ≤ (k-1)*T) :
    m+u+T ≤ Sun19Criterion.fullMass k C ∧
    2*(j+v+Y) ≤ (k-1)*(m+u+T)+Sun19Criterion.fullSkew k Z ∧
    (k-1)*(m+u+T) ≤ 2*(j+v+Y)+Sun19Criterion.fullSkew k Z := by
  unfold Sun19Criterion.fullMass Sun19Criterion.fullSkew
  have cap := Nat.mul_le_mul_left (k-1) (Nat.add_le_add base₁ end₁)
  simp only [Nat.mul_add] at cap ⊢
  omega

set_option maxHeartbeats 1800000 in
theorem realize {k S W e C Z : ℕ} {paid : List ℕ}
    (ran : Table) (layout : Prepared k S W e C Z paid) : Layout19 k S W e C Z paid := by
  intro n r fixed eq hr small already guarded center near
  subst paid
  obtain ⟨p,D,D₀,us,a,ts,space,perm,free,start,plan⟩ := layout
  let f := terminal19 k p D D₀
  obtain ⟨ub,vb⟩ := extraBounds perm
  obtain ⟨tb,yb⟩ := baselineBounds (certified19 ran space).1
  obtain ⟨m,z₁,z₂⟩ := center
  have budget := addBudget m z₁ z₂ ub vb tb yb
  obtain ⟨R,B,inside,hM,hZ⟩ := initialResidual start near budget.1 budget.2.1 budget.2.2
  have hm : mass (fixed ++ ones us) + mass (base (slots f ts)) + f.T + R = S := by
    rw [(plus fixed (ones us)).1,Nat.add_assoc (mass fixed)]
    rw [extras,(plus _ _).1] at hM
    exact hM
  obtain ⟨ready,table⟩ := certified19 ran space
  refine build (R := R) (B := B) (f := f) (fixed++ones us) hr ready table plan
    inside ?_ ?_ (divisibility space free) ?_ (hm.trans_le small) ?_
  · rw [List.map_append,onesSites]
    exact perm
  · intro i x h
    rcases List.mem_append.mp h with h|h
    · exact already i x h
    · obtain ⟨u,_,eq⟩ := List.mem_map.mp h
      have : x=1 := (Prod.mk.inj eq).2.symm
      rw [this]
      exact ⟨by decide,one_dvd _⟩
  · intro z zp zk
    obtain ⟨i,hi,x,hx,dvd⟩ := guarded z zp zk
    exact ⟨i,hi,x,List.mem_append_left _ hx,dvd⟩
  · rw [hm,(plus fixed (ones us)).2,Nat.add_assoc (moment fixed)]
    rw [extras,(plus _ _).2] at hZ
    exact hZ

end SunAt19
end

-- SunGapKernel
section
namespace SunGaps

set_option maxHeartbeats 1200000 in
def pos (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 1 + m%2 + pos (m/2) i

set_option maxHeartbeats 1200000 in
def away (a b i : Nat) : Bool :=
  (decide (i < a) || decide (a+1 < i)) && (decide (i < b) || decide (b+1 < i))

set_option maxHeartbeats 1200000 in
def test (n d m a b p q r s : Nat) : Bool :=
  decide (a+2 ≤ b) && decide (b < n) && decide (s ≤ n) &&
  decide (p < q) && decide (q < r) && decide (r < s) &&
  away a b p && away a b q && away a b r && away a b s &&
  decide (pos m (a+1) = pos m a + 1) && decide (pos m (b+1) = pos m b + 1) &&
  decide (pos m a + d ≤ pos m b) && decide (pos m p + n ≤ pos m s) &&
  decide (pos m q + n ≤ pos m r + 2)

set_option maxHeartbeats 1200000 in
def verify (k n d m w : Nat) : Bool :=
  decide (k ≤ pos m n) ||
    test n d m (w%16) (w/16%16) (w/256%16) (w/4096%16) (w/65536%16) (w/1048576%16)

set_option maxHeartbeats 1200000 in
def scan (k n d : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | len+1, start, w =>
    verify k n d start w && scan k n d len (start+1) (w/16777216)

set_option maxHeartbeats 1200000 in
def Covered (k n d start len : Nat) : Prop :=
  ∀ m, start ≤ m → m < start+len → ∃ w, verify k n d m w = true

set_option maxHeartbeats 1200000 in
theorem chunk {k n d len start w : Nat} (h : scan k n d len start w = true) :
    Covered k n d start len := by
  induction len generalizing start w with
  | zero => intro m a b; omega
  | succ len ih =>
    rw [scan,Bool.and_eq_true] at h
    intro m a b
    by_cases e : start = m
    · exact ⟨w,e ▸ h.1⟩
    · exact ih h.2 m (by omega) (by omega)

set_option maxHeartbeats 1200000 in
theorem join {k n d a b c : Nat}
    (x : Covered k n d a b) (y : Covered k n d (a+b) c) : Covered k n d a (b+c) := by
  intro m lo hi
  by_cases e : m < a+b
  · exact x m lo e
  · exact y m (by omega) (by omega)

end SunGaps
end

-- SunPlace21Core
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 900000 in
def Enough21 (z : Pattern) : Prop :=
  z.k = 21 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
    (z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ (z.P = 8 ∧ z.s = 1 ∧ z.D₀ = 2)) ∧
    2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

set_option maxHeartbeats 900000 in
instance (z : Pattern) : Decidable (Enough21 z) := by unfold Enough21;infer_instance

set_option maxHeartbeats 900000 in
private theorem extend21 {xs : List Pair} {x : Pair} {z : Pattern} {j : ℕ}
    (start : z.s ≤ j) (seq : Sequence z j xs)
    (ord : Zone z (j+xs.length) x)
    (inside : ∀ y ∈ xs, x.p < y.p ∧ y.q < x.q) :
    Sequence z j (xs++[x]) := by
  induction xs generalizing j with
  | nil => exact ⟨ord,by simp,trivial⟩
  | cons y ys ih =>
    obtain ⟨zone,link,tail⟩ := seq
    refine ⟨zone,?_,ih (by omega) tail ?_ (fun w hw => inside w (List.mem_cons_of_mem _ hw))⟩
    · intro w hw
      rcases List.mem_append.mp hw with a | b
      · exact link w a
      · rw [List.mem_singleton] at b
        subst w
        rw [Links,if_neg (by omega)]
        exact inside y List.mem_cons_self
    · rw [show j+1+ys.length=j+(y::ys).length by simp;omega]
      exact ord

set_option maxHeartbeats 900000 in
private theorem inner21 {A : Finset ℕ} {z : Pattern} {n : ℕ}
    (positive : 1 ≤ z.g) (inside : Strip z.k z.s A) (count : 2*n+z.g ≤ A.card+1) :
    ∃ xs : List Pair, xs.length=n ∧ Sequence z z.s xs ∧ Fresh A (sites xs) := by
  induction n generalizing A with
  | zero => exact ⟨[],rfl,trivial,by simp [Fresh,sites]⟩
  | succ n ih =>
    obtain ⟨p,q,pq,both,width,smaller⟩ := outside (show 2 ≤ A.card by omega)
    let B := A \ [p,q].toFinset
    have plenty : A.card ≤ B.card+2 := both.remaining
    have sub : B ⊆ A := sdiff_subset
    obtain ⟨xs,len,seq,fresh⟩ := ih (A := B) (fun i hi => inside i (sub hi)) (by omega)
    have lp := inside p (both.2 p (by simp))
    have uq := inside q (both.2 q (by simp))
    let x : Pair := ⟨p,q⟩
    have good : Zone z (z.s+xs.length) x := by
      dsimp [Zone,x]
      omega
    have prior : ∀ y ∈ xs, p < y.p ∧ y.q < q := by
      intro y hy
      obtain ⟨hp,hq⟩ := members hy
      exact ⟨(smaller _ (fresh.2 _ hp)).1,(smaller _ (fresh.2 _ hq)).2⟩
    refine ⟨xs++[x],by simp [len],extend21 le_rfl seq good prior,?_⟩
    rw [sites_append]
    exact (both.merge fresh).perm List.perm_append_comm

set_option maxHeartbeats 900000 in
theorem adjacency21 {A : Finset ℕ} {a b : ℕ} (order : a ≤ b)
    (inside : ∀ i ∈ A, a ≤ i ∧ i ≤ b) :
    2*A.card+a ≤ b+2+(starts A).card := by
  have strip : Strip (a+b+1) a A := by
    intro i hi
    obtain ⟨l,u⟩ := inside i hi
    exact ⟨l,by omega⟩
  have w := startCount (by omega : 2*a ≤ a+b+1) strip
  omega

set_option maxHeartbeats 900000 in
theorem nested21 {z : Pattern} {p q : ℕ} {A : Finset ℕ}
    (hk : z.k = 21) (hp : z.P = 8) (hs : z.s = 1) (hg : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (width : p+12 ≤ q) (endq : q ≤ 20)
    (after : ∀ i ∈ A, p < i ∧ i < q) (many : 7 ≤ A.card) :
    ∃ ys : List Pair, (⟨p,q⟩::ys).length = z.s+z.J ∧
      Sequence z 0 (⟨p,q⟩::ys) ∧ Fresh A (sites ys) := by
  have strip : Strip z.k z.s A := by
    intro i hi
    obtain ⟨a,b⟩ := after i hi
    omega
  obtain ⟨ys,len,ord,fresh⟩ := inner21 (z:=z) hg strip
    (by omega : 2*z.J+z.g ≤ A.card+1)
  have good : Zone z 0 ⟨p,q⟩ := by dsimp [Zone]; omega
  have link : ∀ y ∈ ys, Links z 0 ⟨p,q⟩ y := by
    intro y hy
    obtain ⟨a,b⟩ := members hy
    rw [Links,if_pos (by omega)]
    exact ⟨(after _ (fresh.2 _ a)).1,(after _ (fresh.2 _ b)).2⟩
  rw [hs] at ord
  exact ⟨ys,by simp;omega,⟨good,link,ord⟩,fresh⟩

end SunSpacing
end

-- SunPick20
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1200000 in
theorem pick20 {U V : Finset ℕ} (enough : 3 ≤ U.card)
    (sub : V ⊆ U) (thin : ∀ x ∈ V, ∀ y ∈ V, y ≤ x+1) :
    ∃ a ∈ U, ∃ b ∈ U, a+2 ≤ b ∧
      ∀ t ∈ V, (t ≤ a+1 ∧ a ≤ t+1) ∨ (t ≤ b+1 ∧ b ≤ t+1) := by
  have non : U.Nonempty := card_pos.mp (by omega)
  let l := U.min' non
  let u := U.max' non
  have hl : l ∈ U := min'_mem U non
  have hu : u ∈ U := max'_mem U non
  have lower : ∀ i ∈ U, l ≤ i := fun i hi => min'_le U i hi
  have upper : ∀ i ∈ U, i ≤ u := fun i hi => le_max' U i hi
  have far : l+2 ≤ u := by
    have size := card_le_card (s:=U) (t:=Icc l u)
      (fun i hi => mem_Icc.mpr ⟨lower _ hi,upper _ hi⟩)
    rw [Nat.card_Icc] at size
    omega
  by_cases ne : V.Nonempty
  · obtain ⟨x,hx⟩ := ne
    by_cases high : l+2 ≤ x
    · exact ⟨l,hl,x,sub hx,high,fun t ht => Or.inr ⟨thin x hx t ht,thin t ht x hx⟩⟩
    by_cases low : x+2 ≤ u
    · exact ⟨x,sub hx,u,hu,low,fun t ht => Or.inl ⟨thin x hx t ht,thin t ht x hx⟩⟩
    refine ⟨l,hl,u,hu,far,?_⟩
    intro t ht
    have lo := lower t (sub ht)
    have hi := upper t (sub ht)
    omega
  · exact ⟨l,hl,u,hu,far,fun t ht => False.elim (ne ⟨t,ht⟩)⟩

set_option maxHeartbeats 1200000 in
theorem ends20 {A : Finset ℕ} {a b : ℕ} (ha : a ∈ starts A)
    (hb : b ∈ starts A) (sep : a+2 ≤ b) : Fresh A (four a (b-a)) := by
  obtain ⟨a0,a1⟩ := mem_filter.mp ha
  obtain ⟨b0,b1⟩ := mem_filter.mp hb
  have eq : a+(b-a)=b := by omega
  refine ⟨?_,?_⟩
  · simp [four,eq]
    omega
  · intro i hi
    simp only [four,eq,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption

set_option maxHeartbeats 1200000 in
theorem reserve20 {A B : Finset ℕ} (sub : B ⊆ A)
    (count : 3 ≤ (starts A).card) (thin : ∀ x ∈ starts B, ∀ y ∈ starts B, y ≤ x+1) :
    ∃ a D, 2 ≤ D ∧ Fresh A (four a D) ∧
      ¬ (∀ t ∈ four a D, t ∈ B) ∧
      ∀ t ∈ starts (A \ (four a D).toFinset), t ∉ B ∨ t+1 ∉ B := by
  have sub' : starts B ⊆ starts A := by
    intro i hi
    obtain ⟨p,q⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨sub p,sub q⟩
  obtain ⟨a,ha,b,hb,sep,cover⟩ := pick20 count sub' thin
  have eq : a+(b-a)=b := by omega
  refine ⟨a,b-a,by omega,ends20 ha hb sep,?_,?_⟩
  · intro all
    have ra : a ∈ starts B := mem_filter.mpr ⟨all _ (by simp [four]),all _ (by simp [four])⟩
    have rb : b ∈ starts B := mem_filter.mpr ⟨all _ (by simp [four,eq]),all _ (by simp [four,eq])⟩
    have h := thin a ra b rb
    omega
  · intro i hi
    by_contra! neg
    obtain ⟨l,u⟩ := mem_filter.mp hi
    have avoid := (mem_sdiff.mp l).2
    have avoid' := (mem_sdiff.mp u).2
    simp only [List.mem_toFinset,four,eq,List.mem_cons,List.not_mem_nil] at avoid avoid'
    have a := cover i (mem_filter.mpr neg)
    omega

end SunSpacing
end

-- SunSpan20
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1800000 in
private theorem charge20 {A B : Finset ℕ} {l r : ℕ}
    (shape : ∀ i ∈ starts A, (i ≤ l ∧ i ∈ B) ∨ (r ≤ i+1 ∧ i+1 ∈ B))
    (ord : l+2 ≤ r) : (starts A).card ≤ B.card := by
  let f : ℕ → ℕ := fun i => if i ≤ l then i else i+1
  apply card_le_card_of_injOn f
  · intro i hi
    dsimp [f]
    split
    next h =>
      rcases shape i hi with g|g
      · exact g.2
      · rcases g with ⟨g,_⟩
        -- The ambiguous crossing does not occur when the middle has positive span.
        omega
    next h => exact ((shape i hi).resolve_left (fun e => h e.1)).2
  · intro i _ j _ eq
    dsimp [f] at eq
    split_ifs at eq <;> omega

set_option maxHeartbeats 1800000 in
theorem span20 {C : Finset ℕ} {p q l r : ℕ}
    (many : 8 ≤ C.card) (gap : l+2 ≤ r)
    (bounds : ∀ i ∈ C, p ≤ i ∧ i ≤ q)
    (inside : ∀ i ∈ C, i = p ∨ i = q ∨ (l ≤ i ∧ i ≤ r))
    (missing : ¬ (p ∈ C ∧ q ∈ C ∧ l ∈ C ∧ r ∈ C))
    (touch : ∀ i ∈ starts C, i ≤ l ∨ r ≤ i+1)
    {a b : ℕ} (ab : a < b) (first : a ∈ C) (last : b ∈ C) (ext : ∀ i ∈ C, a ≤ i ∧ i ≤ b)
    {D : Finset ℕ} (inner : ∀ i ∈ D, i ∈ C ∧ a < i ∧ i < b)
    (ample : 6 ≤ D.card) {u v : ℕ} (uv : u < v)
    (endD : ∀ i ∈ D, u ≤ i ∧ i ≤ v) : a+C.card+3 ≤ b ∧ u+D.card+3 ≤ v := by
  have no : ¬ ({p,q,l,r} : Finset ℕ) ⊆ C := by
    intro h
    exact missing ⟨h (by simp),h (by simp),h (by simp),h (by simp)⟩
  let X := ({p,q,l,r} : Finset ℕ) ∩ C
  have size : X.card ≤ 3 := by
    have h : X ⊂ ({p,q,l,r} : Finset ℕ) := by
      refine ⟨inter_subset_left,fun h => no ?_⟩
      exact h.trans inter_subset_right
    have top : ({p,q,l,r} : Finset ℕ).card ≤ 4 := by
      have a := card_insert_le p ({q,l,r} : Finset ℕ)
      have b := card_insert_le q ({l,r} : Finset ℕ)
      have c := card_insert_le l ({r} : Finset ℕ)
      rw [card_singleton] at c
      omega
    exact Nat.le_of_lt_succ ((card_lt_card h).trans_le top)
  have dec : (starts C).card ≤ X.card := by
    apply charge20 (l:=l) (r:=r) _ (by omega)
    intro i hi
    obtain ⟨ii,ij⟩ := mem_filter.mp hi
    rcases touch i hi with h|h
    · refine Or.inl ⟨h,mem_inter.mpr ⟨?_,ii⟩⟩
      have x := inside i ii
      simp only [mem_insert,mem_singleton]
      omega
    · refine Or.inr ⟨h,mem_inter.mpr ⟨?_,ij⟩⟩
      have x := inside (i+1) ij
      simp only [mem_insert,mem_singleton]
      omega
  have mark : ∀ i ∈ starts D, (i ≤ l ∧ i = l ∧ i ∈ D) ∨
      (r ≤ i+1 ∧ i+1 = r ∧ i+1 ∈ D) := by
    intro i hi
    obtain ⟨ii,ij⟩ := mem_filter.mp hi
    obtain ⟨left,lo,_⟩ := inner i ii
    obtain ⟨right,_,up⟩ := inner (i+1) ij
    have xl := inside i left
    have xr := inside (i+1) right
    have bl := bounds i left
    have br := bounds (i+1) right
    have ba := bounds a (by
      -- The first and last positions are supplied by the chosen extremes.
      exact first)
    have bb := bounds b last
    rcases touch i (mem_filter.mpr ⟨left,right⟩) with h|h
    · exact Or.inl ⟨h,by omega,ii⟩
    · exact Or.inr ⟨h,by omega,ij⟩
  have noBoth : ¬ (l ∈ D ∧ r ∈ D) := by
    rintro ⟨x,y⟩
    obtain ⟨lc,al,_⟩ := inner l x
    obtain ⟨rc,_,rb⟩ := inner r y
    have pa := inside a first
    have pb := inside b last
    have lo := bounds a first
    have up := bounds b last
    exact missing ⟨(show a=p by omega) ▸ first,(show b=q by omega) ▸ last,lc,rc⟩
  have sparse : (starts D).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    rcases mark x hx with ⟨_,eq,m⟩|⟨_,eq,m⟩ <;>
    rcases mark y hy with ⟨_,eq',n⟩|⟨_,eq',n⟩
    · omega
    · exact False.elim (noBoth ⟨eq ▸ m,eq' ▸ n⟩)
    · exact False.elim (noBoth ⟨eq' ▸ n,eq ▸ m⟩)
    · omega
  have big := adjacency21 ab.le ext
  have small := adjacency21 uv.le endD
  omega

end SunSpacing
end

-- SunWidths20
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1800000 in
def surrounds (p q : ℕ) (A : Finset ℕ) : Prop := ∀ i ∈ A, p < i ∧ i < q
set_option maxHeartbeats 1800000 in
def closed (p q : ℕ) (A : Finset ℕ) : Prop := ∀ i ∈ A, p ≤ i ∧ i ≤ q

set_option maxHeartbeats 1800000 in
theorem close20 {A : Finset ℕ} {p q : ℕ} (pq : p < q)
    (inside : surrounds p q (A \ [p,q].toFinset)) : closed p q A := by
  intro i hi
  by_cases n : i=p ∨ i=q
  · omega
  · have b := inside i (mem_sdiff.mpr ⟨hi,by simp;omega⟩)
    omega

set_option maxHeartbeats 1800000 in
theorem widths20 {A : Finset ℕ} (many : 12 ≤ A.card) (cap : ∀ i ∈ A, i ≤ 19) :
    ∃ t D, 2 ≤ D ∧ Fresh A (four t D) ∧
    let C := A \ (four t D).toFinset
    ∀ a b, a < b → a ∈ C → b ∈ C → closed a b C →
    let R := C \ [a,b].toFinset
    ∀ u v, u < v → closed u v R → a+A.card ≤ b+1 ∧ u+A.card ≤ v+3 := by
  obtain ⟨p,q,pq,first,width,inner⟩ := outside (by omega : 2 ≤ A.card)
  let F := A \ [p,q].toFinset
  have nf : A.card ≤ F.card+2 := first.remaining
  have bound := close20 pq inner
  obtain ⟨l,r,lr,second,width',inside⟩ := outside (by omega : 2 ≤ F.card)
  let B := F \ [l,r].toFinset
  have sb : B ⊆ A := (sdiff_subset (s:=F)).trans sdiff_subset
  have pl := (inner l (second.2 l (by simp))).1
  have rq := (inner r (second.2 r (by simp))).2
  have lp : l ∈ A := (mem_sdiff.mp (second.2 l (by simp))).1
  have rp : r ∈ A := (mem_sdiff.mp (second.2 r (by simp))).1
  have pp : p ∈ A := first.2 p (by simp)
  have qp : q ∈ A := first.2 q (by simp)
  have shape : ∀ i ∈ A, i=p ∨ i=q ∨ (l ≤ i ∧ i ≤ r) := by
    intro i hi
    by_cases d : i=p ∨ i=q
    · tauto
    · exact Or.inr (Or.inr (close20 lr inside i (mem_sdiff.mpr ⟨hi,by simp;omega⟩)))
  by_cases thin : ∀ x ∈ starts B, ∀ y ∈ starts B, y ≤ x+1
  · have full := adjacency21 (by decide : 0 ≤ 19) (A:=A)
      (fun i hi => ⟨Nat.zero_le _,cap i hi⟩)
    obtain ⟨t,D,lo,fin,no,left⟩ := reserve20 sb (by omega) thin
    refine ⟨t,D,lo,fin,?_⟩
    intro C a b ab ac bc ext R u v uv endR
    have nc : A.card ≤ C.card+4 := fin.remaining
    have sr : R ⊆ C := sdiff_subset
    have nr := card_le_card_sdiff_add_card (s:=C) (t:=[a,b].toFinset)
    have nr' := List.toFinset_card_le (l:=[a,b])
    change C.card ≤ R.card+[a,b].toFinset.card at nr
    change [a,b].toFinset.card ≤ 2 at nr'
    have sc : C ⊆ A := sdiff_subset
    have missing : ¬ (p ∈ C ∧ q ∈ C ∧ l ∈ C ∧ r ∈ C) := by
      rintro ⟨x,y,x',y'⟩
      apply no
      intro i hi
      have away : i ∉ C := fun ci => (mem_sdiff.mp ci).2 (List.mem_toFinset.mpr hi)
      have ip : i ≠ p := fun e => away (e.symm ▸ x)
      have iq : i ≠ q := fun e => away (e.symm ▸ y)
      have il : i ≠ l := fun e => away (e.symm ▸ x')
      have ir : i ≠ r := fun e => away (e.symm ▸ y')
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨fin.2 _ hi,by simp [ip,iq]⟩,by simp [il,ir]⟩
    have touch : ∀ i ∈ starts C, i ≤ l ∨ r ≤ i+1 := by
      intro i hi
      by_contra! bad
      obtain ⟨x,y⟩ := mem_filter.mp hi
      apply (left i hi).elim
      · intro h
        exact h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sc x,by simp;omega⟩,by simp;omega⟩)
      · intro h
        exact h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sc y,by simp;omega⟩,by simp;omega⟩)
    have peel : ∀ i ∈ R, i ∈ C ∧ a < i ∧ i < b := by
      intro i hi
      obtain ⟨x,y⟩ := mem_sdiff.mp hi
      have e := ext i x
      simp at y
      exact ⟨x,by omega⟩
    have spans := span20 (by omega : 8 ≤ C.card) (by omega : l+2 ≤ r)
      (fun i hi => bound i (sc hi)) (fun i hi => shape i (sc hi))
      missing touch ab ac bc ext peel (by omega) uv endR
    omega
  · push Not at thin
    obtain ⟨x,hx,y,hy,d⟩ := thin
    have take := ends20 hx hy (by omega)
    refine ⟨x,y-x,by omega,take.weaken sb,?_⟩
    intro C a b ab _ _ ext R u v uv endR
    have keep : ∀ i ∈ A, (i=p ∨ i=q ∨ i=l ∨ i=r) → i ∈ C := by
      intro i hi he
      refine mem_sdiff.mpr ⟨hi,?_⟩
      intro mem
      obtain ⟨lo,up⟩ := inside i (take.2 i (List.mem_toFinset.mp mem))
      omega
    have left := ext p (keep _ pp (by simp))
    have right := ext q (keep _ qp (by simp))
    have lR : l ∈ R := mem_sdiff.mpr ⟨keep _ lp (by simp),by simp;omega⟩
    have rR : r ∈ R := mem_sdiff.mpr ⟨keep _ rp (by simp),by simp;omega⟩
    have lo := endR l lR
    have up := endR r rR
    omega

end SunSpacing
end

-- SunPlacement20
section
namespace SunSpacing
open Finset

set_option maxHeartbeats 1400000 in
def Extra (z : Pattern) : Prop :=
  z.k ≤ 20 ∧ z.P+12 ≤ z.k ∧ z.D₀ = 2 ∧ (z.s = 1 ∨ z.s = 2)

set_option maxHeartbeats 1400000 in
instance (z : Pattern) : Decidable (Extra z) := by unfold Extra; infer_instance

set_option maxHeartbeats 1400000 in
def Enough20 (z : Pattern) : Prop :=
  z.k = 20 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
  (z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z) ∧ 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

set_option maxHeartbeats 1400000 in
instance (z : Pattern) : Decidable (Enough20 z) := by unfold Enough20; infer_instance

set_option maxHeartbeats 1400000 in
private theorem extend20 {xs : List Pair} {x : Pair} {z : Pattern} {j : ℕ}
    (start : z.s ≤ j) (seq : Sequence z j xs)
    (ord : Zone z (j+xs.length) x)
    (inside : ∀ y ∈ xs, x.p < y.p ∧ y.q < x.q) :
    Sequence z j (xs++[x]) := by
  induction xs generalizing j with
  | nil => exact ⟨ord,by simp,trivial⟩
  | cons y ys ih =>
    obtain ⟨zone,link,tail⟩ := seq
    refine ⟨zone,?_,ih (by omega) tail ?_ (fun w hw => inside w (List.mem_cons_of_mem _ hw))⟩
    · intro w hw
      rcases List.mem_append.mp hw with a | b
      · exact link w a
      · rw [List.mem_singleton] at b
        subst w
        rw [Links,if_neg (by omega)]
        exact inside y List.mem_cons_self
    · rw [show j+1+ys.length=j+(y::ys).length by simp;omega]
      exact ord

set_option maxHeartbeats 1400000 in
theorem nested {A : Finset ℕ} {z : Pattern} {n : ℕ}
    (positive : 1 ≤ z.g) (inside : Strip z.k z.s A) (count : 2*n+z.g ≤ A.card+1) :
    ∃ xs : List Pair, xs.length=n ∧ Sequence z z.s xs ∧ Fresh A (sites xs) := by
  induction n generalizing A with
  | zero => exact ⟨[],rfl,trivial,by simp [Fresh,sites]⟩
  | succ n ih =>
    obtain ⟨p,q,pq,both,width,smaller⟩ := outside (show 2 ≤ A.card by omega)
    let B := A \ [p,q].toFinset
    have plenty : A.card ≤ B.card+2 := both.remaining
    have sub : B ⊆ A := sdiff_subset
    obtain ⟨xs,len,seq,fresh⟩ := ih (A := B) (fun i hi => inside i (sub hi)) (by omega)
    have lp := inside p (both.2 p (by simp))
    have uq := inside q (both.2 q (by simp))
    let x : Pair := ⟨p,q⟩
    have good : Zone z (z.s+xs.length) x := by
      dsimp [Zone,x]
      omega
    have prior : ∀ y ∈ xs, p < y.p ∧ y.q < q := by
      intro y hy
      obtain ⟨hp,hq⟩ := members hy
      exact ⟨(smaller _ (fresh.2 _ hp)).1,(smaller _ (fresh.2 _ hq)).2⟩
    refine ⟨xs++[x],by simp [len],extend20 le_rfl seq good prior,?_⟩
    rw [sites_append]
    exact (both.merge fresh).perm List.perm_append_comm

set_option maxHeartbeats 1400000 in
theorem exceptional {A : Finset ℕ} {z : Pattern}
    (extra : Extra z) (positive : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (room : z.k ≤ A.card+z.P) (bounds : ∀ i ∈ A, i < z.k) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧ Fresh A (sites xs ++ four p D) := by
  obtain ⟨top,wide,adj,mode⟩ := extra
  have count : 12 ≤ A.card := by omega
  obtain ⟨t,D,d2,res,span⟩ := widths20 count (fun i hi => by have := bounds i hi;omega)
  have endD := bounds _ (res.2 (t+D+1) (by simp [four]))
  let C := A \ (four t D).toFinset
  have nc : A.card ≤ C.card+4 := res.remaining
  obtain ⟨a,b,ab,first,_,inC⟩ := outside (by omega : 2 ≤ C.card)
  have ac := first.2 a (by simp)
  have bc := first.2 b (by simp)
  have bk := bounds b (mem_sdiff.mp bc).1
  let R := C \ [a,b].toFinset
  have nr : C.card ≤ R.card+2 := first.remaining
  obtain ⟨u,v,uv,second,_,inR⟩ := outside (by omega : 2 ≤ R.card)
  obtain ⟨width,width'⟩ := span a b ab ac bc (close20 ab inC) u v uv (close20 uv inR)
  have z0 : Zone z 0 ⟨a,b⟩ := by dsimp [Zone];omega
  have links : ∀ xs : List Pair, Fresh R (sites xs) → ∀ y ∈ xs, Links z 0 ⟨a,b⟩ y := by
    intro xs good y hy
    obtain ⟨p,q⟩ := members hy
    rw [Links,if_pos (by omega)]
    exact ⟨(inC _ (good.2 _ p)).1,(inC _ (good.2 _ q)).2⟩
  rcases mode with mode|mode
  · have strip : Strip z.k z.s R := by
      intro i hi
      have h := inC i hi
      omega
    obtain ⟨xs,n,seq,all⟩ := nested (z:=z) positive strip
      (by omega : 2*z.J+z.g ≤ R.card+1)
    rw [mode] at seq
    exact ⟨⟨a,b⟩::xs,t,D,by simp;omega,⟨z0,links xs all,seq⟩,by omega,by omega,by omega,
      (res.merge (first.merge all)).perm List.perm_append_comm⟩
  · have au := inC u (second.2 u (by simp))
    have bv := inC v (second.2 v (by simp))
    let B := R \ [u,v].toFinset
    have nb : R.card ≤ B.card+2 := second.remaining
    have strip : Strip z.k z.s B := by
      intro i hi
      have h := inR i hi
      omega
    obtain ⟨xs,n,seq,all⟩ := nested (z:=z) positive strip
      (by omega : 2*z.J+z.g ≤ B.card+1)
    rw [mode] at seq
    have z1 : Zone z 1 ⟨u,v⟩ := by dsimp [Zone];omega
    have link1 : ∀ y ∈ xs, Links z 1 ⟨u,v⟩ y := by
      intro y hy
      obtain ⟨p,q⟩ := members hy
      rw [Links,if_pos (by omega)]
      exact ⟨(inR _ (all.2 _ p)).1,(inR _ (all.2 _ q)).2⟩
    have both : Fresh R (sites (⟨u,v⟩::xs)) := second.merge all
    exact ⟨⟨a,b⟩::⟨u,v⟩::xs,t,D,by simp;omega,⟨z0,links _ both,z1,link1,seq⟩,
      by omega,by omega,by omega,(res.merge (first.merge both)).perm List.perm_append_comm⟩

set_option maxHeartbeats 1400000 in
theorem extraPlacement {z : Pattern} (positive : 1 ≤ z.g) (adj : 2 ≤ z.D₀)
    (space : z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  rcases space with normal|extra
  · obtain ⟨xs,p,D,len,sp,lo,up,hi,all⟩ := placement (z:=z) ⟨positive,adj,normal,budget⟩ nd inBounds few
    exact ⟨xs,p,D,len,sp,lo,by omega,hi,all⟩
  · have ready : Fresh (Finset.range z.k) paid :=
      ⟨nd,fun i hi => Finset.mem_range.mpr (inBounds i hi)⟩
    let A := Finset.range z.k \ paid.toFinset
    have bound : (Finset.range z.k).card ≤ A.card + paid.length := ready.remaining
    rw [card_range] at bound
    obtain ⟨xs,p,D,len,order,lo,hi,room,sites_ok⟩ := exceptional (A:=A)
      extra positive budget (by omega) (fun _ hi => mem_range.mp (mem_sdiff.mp hi).1)
    exact ⟨xs,p,D,len,order,lo,hi,room,ready.merge sites_ok⟩

set_option maxHeartbeats 1400000 in
theorem placement20 {z : Pattern} (ok : Enough20 z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 18 ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  obtain ⟨hk,positive,adj,space,budget⟩ := ok
  obtain ⟨xs,p,D,len,sp,lo,up,hi,all⟩ := extraPlacement positive adj space budget nd inBounds few
  exact ⟨xs,p,D,len,sp,lo,by omega,hi,all⟩

end SunSpacing
end

-- SunGapProof
section
namespace SunGaps
open Finset SunSpacing

set_option maxHeartbeats 1400000 in
def Fit (x : ℕ → ℕ) (m n : ℕ) : Prop :=
  ∀ i < n, x i + pos m (i+1) ≤ x (i+1) + pos m i ∧
    (pos m (i+1) = pos m i + 1 → x (i+1) = x i + 1)

set_option maxHeartbeats 1400000 in
theorem capture {n : ℕ} {x : ℕ → ℕ} (inc : ∀ i < n, x i < x (i+1)) :
    ∃ m, m < 2^n ∧ Fit x m n := by
  induction n generalizing x with
  | zero => exact ⟨0,by decide,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨m,small,ok⟩ := ih (x:=fun i => x (i+1)) (fun i hi => inc _ (by omega))
    let b := if x 1 = x 0 + 1 then 0 else 1
    have bb : b ≤ 1 := by unfold b;split <;> omega
    refine ⟨2*m+b,by rw [pow_succ];omega,?_⟩
    have div : (2*m+b)/2=m := by omega
    have digit : (2*m+b)%2=b := by omega
    intro i hi
    cases i with
    | zero =>
      have start := inc 0 (by omega)
      change x 0 < x 1 at start
      simp only [Nat.zero_add,pos,digit]
      unfold b
      split <;> omega
    | succ i =>
      have h := ok i (by omega)
      dsimp only at h
      have eq (j : ℕ) : pos (2*m+b) (j+1) = 1+(2*m+b)%2+pos m j := by rw [pos,div]
      rw [eq (i+1),eq i]
      omega

set_option maxHeartbeats 1400000 in
theorem Fit.span {n m : ℕ} {x : ℕ → ℕ} (ok : Fit x m n)
    {i j : ℕ} (lo : i ≤ j) (hi : j ≤ n) : x i + pos m j ≤ x j + pos m i := by
  induction j with
  | zero => have e : i=0 := by omega
            rw [e]
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    have s := ih (by omega) (by omega)
    have r := (ok j (by omega)).1
    omega

set_option maxHeartbeats 1400000 in
theorem gather {A : Finset ℕ} {n : ℕ} (many : n+1 ≤ A.card) :
    ∃ x : ℕ → ℕ, (∀ i ≤ n, x i ∈ A) ∧
      (∀ i j, i < j → j ≤ n → x i < x j) := by
  let x := fun i : ℕ => if h : i < A.card then A.orderEmbOfFin rfl ⟨i,h⟩ else 0
  refine ⟨x,?_,?_⟩
  · intro i hi
    rw [show x i = A.orderEmbOfFin rfl ⟨i,by omega⟩ by simp [x,show i < A.card by omega]]
    exact orderEmbOfFin_mem _ _ _
  · intro i j ij jn
    dsimp only [x]
    rw [dif_pos (by omega : i < A.card),dif_pos (by omega : j < A.card)]
    exact (A.orderEmbOfFin rfl).strictMono ij

end SunGaps
end

-- SunGapLift
section
namespace SunGaps
open Finset SunSpacing

set_option maxHeartbeats 1800000 in
def Lifted (A : Finset ℕ) (n d : ℕ) : Prop :=
  ∃ t D, d ≤ D ∧ Fresh A (four t D) ∧
    let C := A \ (four t D).toFinset
    ∃ p q r s, p ∈ C ∧ q ∈ C ∧ r ∈ C ∧ s ∈ C ∧
      p < q ∧ q < r ∧ r < s ∧ p+n ≤ s ∧ q+n ≤ r+2

set_option maxHeartbeats 1800000 in
private theorem unaffected {x : ℕ → ℕ} {A : Finset ℕ} {n a b i : ℕ}
    (mem : ∀ j ≤ n, x j ∈ A) (inc : ∀ l r, l < r → r ≤ n → x l < x r)
    (ha : x (a+1) = x a + 1) (hb : x (b+1) = x b + 1)
    (ab : a+2 ≤ b) (bn : b < n) (small : i ≤ n) (kept : away a b i = true) :
    x i ∈ A \ (four (x a) (x b-x a)).toFinset := by
  have ax := inc a b (by omega) (by omega)
  have eq : x a+(x b-x a)=x b := by omega
  simp only [away,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at kept
  have left : x i < x a ∨ x a + 1 < x i := by
    rcases kept.1 with l|r
    · exact Or.inl (inc i a l (by omega))
    · exact Or.inr (ha ▸ inc (a+1) i r small)
  have right : x i < x b ∨ x b + 1 < x i := by
    rcases kept.2 with l|r
    · exact Or.inl (inc i b l (by omega))
    · exact Or.inr (hb ▸ inc (b+1) i r small)
  refine mem_sdiff.mpr ⟨mem i small,?_⟩
  simp [four,eq]
  omega

set_option maxHeartbeats 1800000 in
private theorem interpret {n d m a b p q r s : ℕ} {x : ℕ → ℕ} {A : Finset ℕ}
    (mem : ∀ j ≤ n, x j ∈ A) (inc : ∀ l t, l < t → t ≤ n → x l < x t)
    (ok : Fit x m n) (done : test n d m a b p q r s = true) : Lifted A n d := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at done
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ab,bn⟩,sn⟩,pq⟩,qr⟩,rs⟩,hp⟩,hq⟩,hr⟩,hs⟩,ea⟩,eb⟩,sep⟩,wide⟩,wide'⟩ := done
  have ha := (ok a (by omega)).2 ea
  have hb := (ok b bn).2 eb
  have ra : x a ∈ starts A :=
    mem_filter.mpr ⟨mem a (by omega),ha ▸ mem (a+1) (by omega)⟩
  have rb : x b ∈ starts A :=
    mem_filter.mpr ⟨mem b (by omega),hb ▸ mem (b+1) (by omega)⟩
  have step := inc (a+1) b (by omega) (by omega)
  have h1 := ok.span (i:=a) (j:=b) (by omega) (by omega)
  have h2 := ok.span (i:=p) (j:=s) (by omega) sn
  have h3 := ok.span (i:=q) (j:=r) qr.le (by omega)
  have safe := fun i => unaffected (i:=i) mem inc ha hb ab bn
  refine ⟨x a,x b-x a,by omega,ends20 ra rb (by omega),x p,x q,x r,x s,
    safe p (by omega) hp,safe q (by omega) hq,safe r (by omega) hr,safe s sn hs,
    inc _ _ pq (by omega),inc _ _ qr (by omega),inc _ _ rs sn,by omega,by omega⟩

set_option maxHeartbeats 1800000 in
theorem lift {k n d : ℕ} {A : Finset ℕ} (cert : Covered k n d 0 (2^n))
    (many : n+1 ≤ A.card) (small : ∀ i ∈ A, i < k) : Lifted A n d := by
  obtain ⟨x,mem,inc⟩ := gather many
  obtain ⟨m,lo,ok⟩ := capture (n:=n) (x:=x) (fun i hi => inc i (i+1) (by omega) hi)
  obtain ⟨w,h⟩ := cert m (Nat.zero_le _) (by omega)
  have s := ok.span (i:=0) (j:=n) (Nat.zero_le n) le_rfl
  have sp := small _ (mem n le_rfl)
  rw [pos] at s
  simp only [verify,Bool.or_eq_true,decide_eq_true_eq] at h
  exact interpret mem inc ok (h.resolve_left (by omega))

end SunGaps
end

-- SunGapArrange
section
namespace SunGaps
open SunSpacing Finset

set_option maxHeartbeats 1900000 in
theorem arrange {A : Finset ℕ} {z : Pattern}
    (rich : z.P+8 ≤ z.k) (mode : z.s = 1 ∨ z.s = 2) {d : ℕ} (adj : z.D₀ ≤ d)
    (picked : Lifted A (z.k-z.P-1) d) (positive : 1 ≤ z.g)
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1)
    (room : z.k ≤ A.card+z.P) (bounds : ∀ i ∈ A, i < z.k) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧ Fresh A (sites xs ++ four p D) := by
  obtain ⟨t,D,d2,res,p,q,r,s,hp,hq,hr,hs,pq,qr,rs,w,w'⟩ := picked
  have endD := bounds _ (res.2 (t+D+1) (by simp [four]))
  let C := A \ (four t D).toFinset
  have nc : A.card ≤ C.card+4 := res.remaining
  obtain ⟨a,b,ab,first,_,inC⟩ := outside (by omega : 2 ≤ C.card)
  have bc := first.2 b (by simp)
  have bk := bounds b (mem_sdiff.mp bc).1
  let R := C \ [a,b].toFinset
  have nr : C.card ≤ R.card+2 := first.remaining
  obtain ⟨u,v,uv,second,_,inR⟩ := outside (by omega : 2 ≤ R.card)
  have low := (close20 ab inC p hp).1
  have high := (close20 ab inC s hs).2
  have keepQ : q ∈ R := mem_sdiff.mpr ⟨hq,by simp;omega⟩
  have keepR : r ∈ R := mem_sdiff.mpr ⟨hr,by simp;omega⟩
  have width : a+z.k ≤ b+z.P+1 := by omega
  have width' : u+z.k ≤ v+z.P+3 := by
    have l := (close20 uv inR q keepQ).1
    have h := (close20 uv inR r keepR).2
    omega
  have z0 : Zone z 0 ⟨a,b⟩ := by dsimp [Zone];omega
  have links : ∀ xs : List Pair, Fresh R (sites xs) → ∀ y ∈ xs, Links z 0 ⟨a,b⟩ y := by
    intro xs good y hy
    obtain ⟨p,q⟩ := members hy
    rw [Links,if_pos (by omega)]
    exact ⟨(inC _ (good.2 _ p)).1,(inC _ (good.2 _ q)).2⟩
  rcases mode with mode|mode
  · have strip : Strip z.k z.s R := by
      intro i hi
      have h := inC i hi
      omega
    obtain ⟨xs,n,seq,all⟩ := nested (z:=z) positive strip
      (by omega : 2*z.J+z.g ≤ R.card+1)
    rw [mode] at seq
    exact ⟨⟨a,b⟩::xs,t,D,by simp;omega,⟨z0,links xs all,seq⟩,by omega,by omega,by omega,
      (res.merge (first.merge all)).perm List.perm_append_comm⟩
  · have au := inC u (second.2 u (by simp))
    have bv := inC v (second.2 v (by simp))
    let B := R \ [u,v].toFinset
    have nb : R.card ≤ B.card+2 := second.remaining
    have strip : Strip z.k z.s B := by
      intro i hi
      have h := inR i hi
      omega
    obtain ⟨xs,n,seq,all⟩ := nested (z:=z) positive strip
      (by omega : 2*z.J+z.g ≤ B.card+1)
    rw [mode] at seq
    have z1 : Zone z 1 ⟨u,v⟩ := by dsimp [Zone];omega
    have link1 : ∀ y ∈ xs, Links z 1 ⟨u,v⟩ y := by
      intro y hy
      obtain ⟨p,q⟩ := members hy
      rw [Links,if_pos (by omega)]
      exact ⟨(inR _ (all.2 _ p)).1,(inR _ (all.2 _ q)).2⟩
    have both : Fresh R (sites (⟨u,v⟩::xs)) := second.merge all
    exact ⟨⟨a,b⟩::⟨u,v⟩::xs,t,D,by simp;omega,⟨z0,links _ both,z1,link1,seq⟩,
      by omega,by omega,by omega,(res.merge (first.merge both)).perm List.perm_append_comm⟩

set_option maxHeartbeats 1900000 in
theorem place {z : Pattern} (positive : 1 ≤ z.g) (adj : 2 ≤ z.D₀)
    (space : z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z ∨
       z.P+8 ≤ z.k ∧ (z.s = 1 ∨ z.s = 2) ∧ ∃ d, z.D₀ ≤ d ∧ Covered z.k (z.k-z.P-1) d 0 (2^(z.k-z.P-1)))
    (budget : 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D+2 ≤ z.k ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  rcases space with normal|extra|⟨rich,mode,d,lo,cert⟩
  · exact extraPlacement positive adj (Or.inl normal) budget nd inBounds few
  · exact extraPlacement positive adj (Or.inr extra) budget nd inBounds few
  · have ready : Fresh (Finset.range z.k) paid :=
      ⟨nd,fun i hi => Finset.mem_range.mpr (inBounds i hi)⟩
    let A := Finset.range z.k \ paid.toFinset
    have bound : (Finset.range z.k).card ≤ A.card + paid.length := ready.remaining
    rw [card_range] at bound
    have small : ∀ i ∈ A, i < z.k := fun _ hi => mem_range.mp (mem_sdiff.mp hi).1
    have select := lift cert (by omega : z.k-z.P-1+1 ≤ A.card) small
    obtain ⟨xs,p,D,len,order,lo,hi,room,sites_ok⟩ := arrange
      rich mode lo select positive budget (by omega) small
    exact ⟨xs,p,D,len,order,lo,hi,room,ready.merge sites_ok⟩

end SunGaps
end

-- SunGap19P7
section
namespace SunGaps

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_0 : Covered 19 11 3 0 128 :=
  chunk (w := 0x9610a7ba3270ba3071ba3270ba1072ba3270ba3071ba3270ba1073ba3270ba3071ba3270ba1072ba3270ba3071ba3270ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1072ba3240ba3041ba3240ba1075ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba1073ba1073ba1073ba1052ba1052ba1052ba1052b81096ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba1063ba1063ba1063ba1062ba1062ba1062ba1062ba1085ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba1053ba1053ba1053ba1052ba1052ba1052ba1052ba1074ba1074ba1074ba1074ba1042ba1042ba1042ba1042ba1063ba1063ba1063ba1063ba1052ba1052ba1052ba1052) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_128 : Covered 19 11 3 128 128 :=
  chunk (w := 0xba3280ba3081ba3280ba1082ba3280ba3081ba3280ba1083ba3280ba3081ba3280ba1082ba3280ba3081ba3280ba1084ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1083ba3240ba3041ba3240ba1082ba3240ba3041ba3240ba1085ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1084ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1083ba3240ba3041ba3240ba1052ba3240ba3041ba3240ba1086ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240ba1085ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1084ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba1063ba1063ba1063ba1052ba1052ba1052ba1052) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_256 : Covered 19 11 3 256 128 :=
  chunk (w := 0xba3270ba3071ba3270ba1072ba3270ba3071ba3270ba1073ba3270ba3071ba3270ba1072ba3270ba3071ba3270ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1072ba3240ba3041ba3240ba1075ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1052ba3240ba3041ba3240b81096ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240b81095ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba1063ba1063ba1063ba1052ba1052ba1052ba1052) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_384 : Covered 19 11 3 384 128 :=
  chunk (w := 0xb83290000000ba5420b83091b83290000000ba5230ba5031ba5230b81092ba5420b83091ba5230000000ba3240ba3041ba3240ba1042ba5420ba3041ba3240b81093ba5230ba5031ba5230b81092ba5420ba3041ba5230000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250b81094ba3240ba3041ba3240ba1042ba3240ba3041ba3240b81093ba3240ba3041ba3240ba1052ba3240ba3041ba3240000000ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240b81095ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250b81094ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1052ba3240ba3041ba3240) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_512 : Covered 19 11 3 512 128 :=
  chunk (w := 0xba3270ba3071ba3270ba1072ba3270ba3071ba3270ba1073ba3270ba3071ba3270ba1072ba3270ba3071ba3270ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1072ba3240ba3041ba3240ba1075ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1052ba3240ba3041ba32409810a6ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240ba1085ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba1063ba1063ba1063ba1052ba1052ba1052ba1052) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_640 : Covered 19 11 3 640 128 :=
  chunk (w := 0xba3280000000ba5420ba3081ba3280000000ba5230ba5031ba5230ba1082ba5420ba3081ba5230000000ba3240ba3041ba3240ba1042ba5420ba3041ba3240ba1083ba5230ba5031ba5230ba1082ba5420ba3041ba5230000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1084ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1083ba3240ba3041ba3240ba1052ba3240ba3041ba3240000000ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240ba1085ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1084ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1052ba3240ba3041ba3240) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_768 : Covered 19 11 3 768 128 :=
  chunk (w := 0xba3270000000ba5420ba3071ba3270000000ba5230ba5031ba5230ba1072ba5420ba3071ba5230000000ba3240ba3041ba3240ba1042ba5420ba3041ba3240ba1073ba5230ba5031ba5230ba1072ba5420ba3041ba5230000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1052ba3240ba3041ba3240000000ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba32409810a5ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1052ba3240ba3041ba3240) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_896 : Covered 19 11 3 896 128 :=
  chunk (w := 0x9832a0000000000000000000ba5230000000ba54209830a1ba5230000000000000000000ba3240000000ba5420ba3041ba3240000000ba5230ba5031ba52309810a2ba5420ba3041ba5230000000000000000000ba3250000000ba5420ba3051ba3250000000ba5230ba5031ba5230ba1052ba5420ba3051ba5230000000ba3240ba3041ba3240ba1042ba5420ba3041ba32409810a3ba5230ba5031ba5230ba1052ba5420ba3041ba5230000000000000000000ba3260000000ba5420ba3061ba3260000000ba5230ba5031ba5230ba1062ba5420ba3061ba5230000000ba3240ba3041ba3240ba1042ba5420ba3041ba3240ba1063ba5230ba5031ba5230ba1062ba5420ba3041ba5230000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba32509810a4ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1052ba3240ba3041ba3240) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_1024 : Covered 19 11 3 1024 128 :=
  chunk (w := 0xba3270ba3071ba3270ba1072ba3270ba3071ba3270ba1073ba3270ba3071ba3270ba1072ba3270ba3071ba3270ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1072ba3240ba3041ba3240ba1075ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba1073ba1073ba1073ba1052ba1052ba1052ba1052b81096ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba1063ba1063ba1063ba1062ba1062ba1062ba1062ba1085ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba1053ba1053ba1053ba1052ba1052ba1052ba1052ba1074ba1074ba1074ba1074ba1042ba1042ba1042ba1042ba1063ba1063ba1063ba1063ba1052ba1052ba1052ba1052) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_1152 : Covered 19 11 3 1152 128 :=
  chunk (w := 0xba3280000000ba3280ba3081ba3280000000ba3280ba3081ba3280ba1082ba3280ba3081ba3280000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1083ba3240ba3041ba3240ba1082ba3240ba3041ba3240000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1084ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1083ba3240ba3041ba3240ba1052ba3240ba3041ba3240000000ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240ba1085ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1084ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba1063ba1063ba1063ba1052ba1052ba1052ba1052) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_1280 : Covered 19 11 3 1280 128 :=
  chunk (w := 0xba3270000000ba3270ba3071ba3270000000ba3270ba3071ba3270ba1072ba3270ba3071ba3270000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1072ba3240ba3041ba3240000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1052ba3240ba3041ba3240000000ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240b81095ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba1063ba1063ba1063ba1052ba1052ba1052ba1052) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_1408 : Covered 19 11 3 1408 128 :=
  chunk (w := 0xb83290000000000000000000ba5230000000ba5420b83091ba5230000000000000000000ba3240000000ba5420ba3041ba3240000000ba5230ba5031ba5230b81092ba5420ba3041ba5230000000000000000000ba3250000000ba3250ba3051ba3250000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240b81093ba3240ba3041ba3240ba1052ba3240ba3041ba3240000000000000000000ba3260000000ba3260ba3061ba3260000000ba3260ba3061ba3260ba1062ba3260ba3061ba3260000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250b81094ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1052ba3240ba3041ba3240) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_1536 : Covered 19 11 3 1536 128 :=
  chunk (w := 0xba3270000000ba3270ba3071ba3270000000ba3270ba3071ba3270ba1072ba3270ba3071ba3270000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1072ba3240ba3041ba3240000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1052ba3240ba3041ba3240000000ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1063ba3260ba3061ba3260ba1062ba3260ba3061ba3260ba1064ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240ba1085ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba1063ba1063ba1063ba1052ba1052ba1052ba1052) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_1664 : Covered 19 11 3 1664 128 :=
  chunk (w := 0xba3280000000000000000000ba5230000000ba5420ba3081ba5230000000000000000000ba3240000000ba5420ba3041ba3240000000ba5230ba5031ba5230ba1082ba5420ba3041ba5230000000000000000000ba3250000000ba3250ba3051ba3250000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1083ba3240ba3041ba3240ba1052ba3240ba3041ba3240000000000000000000ba3260000000ba3260ba3061ba3260000000ba3260ba3061ba3260ba1062ba3260ba3061ba3260000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1084ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1052ba3240ba3041ba3240) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_1792 : Covered 19 11 3 1792 128 :=
  chunk (w := 0xba3270000000000000000000ba5230000000ba5420ba3071ba5230000000000000000000ba3240000000ba5420ba3041ba3240000000ba5230ba5031ba5230ba1072ba5420ba3041ba5230000000000000000000ba3250000000ba3250ba3051ba3250000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1073ba3240ba3041ba3240ba1052ba3240ba3041ba3240000000000000000000ba3260000000ba3260ba3061ba3260000000ba3260ba3061ba3260ba1062ba3260ba3061ba3260000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1062ba3240ba3041ba3240000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1053ba3250ba3051ba3250ba1052ba3250ba3051ba3250ba1074ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1052ba3240ba3041ba3240) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_11_3_1920 : Covered 19 11 3 1920 128 :=
  chunk (w := 0xba5230000000000000000000000000000000000000000000ba3240000000000000000000ba5230000000ba5420ba3041ba5230000000000000000000000000000000000000000000ba3250000000000000000000ba5230000000ba5420ba3051ba5230000000000000000000ba3240000000ba5420ba3041ba3240000000ba5230ba5031ba5230ba1052ba5420ba3041ba5230000000000000000000000000000000000000000000ba3260000000000000000000ba5230000000ba5420ba3061ba5230000000000000000000ba3240000000ba5420ba3041ba3240000000ba5230ba5031ba5230ba1062ba5420ba3041ba5230000000000000000000ba3250000000ba3250ba3051ba3250000000ba3250ba3051ba3250ba1052ba3250ba3051ba3250000000ba3240ba3041ba3240ba1042ba3240ba3041ba3240ba1063ba3240ba3041ba3240ba1052ba3240ba3041ba3240) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem gaps19_11_3 : Covered 19 11 3 0 2048 :=
  (join (b := 1024) (c := 1024) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_11_3_0 gaps19_11_3_128) (join (b := 128) (c := 128) gaps19_11_3_256 gaps19_11_3_384)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_11_3_512 gaps19_11_3_640) (join (b := 128) (c := 128) gaps19_11_3_768 gaps19_11_3_896))) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_11_3_1024 gaps19_11_3_1152) (join (b := 128) (c := 128) gaps19_11_3_1280 gaps19_11_3_1408)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_11_3_1536 gaps19_11_3_1664) (join (b := 128) (c := 128) gaps19_11_3_1792 gaps19_11_3_1920))))

end SunGaps
end

-- SunGap19P6
section
namespace SunGaps

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_0 : Covered 19 12 5 0 128 :=
  chunk (w := 0xcb3270cb3071cb3270cb1072cb3270cb3071cb3270cb1073cb3270cb3071cb3270cb1072cb3270cb3071cb3270cb1074cb3240cb3041cb3240cb1072cb3240cb3071cb3240cb1073cb3240cb3071cb3240cb1072cb3240cb3071cb3270cb1095cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1072cb3250cb3051cb3250cb1084cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb1073cb1073cb1073cb1072cb1072cb1072cb1072a910b6cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1063cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1084cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb1073cb1073cb1073cb1062cb1062cb1062cb1062c910a5cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb1073cb1073cb1073cb1062cb1062cb1062cb1062cb1094cb1094cb1094cb1094cb1062cb1062cb1062cb1062cb1083cb1083cb1083cb1083cb1072cb1072cb1072cb1072) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_128 : Covered 19 12 5 128 128 :=
  chunk (w := 0xcb3280000000cb3280cb3081cb3280000000cb3280cb3081cb3280cb1082cb3280cb3081cb3280000000cb3240cb3041cb3240cb1082cb3240cb3081cb3240cb1083cb3240cb3081cb3240cb1082cb3240cb3081cb3280000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1083cb3250cb3051cb3250cb1082cb3250cb3051cb3250cb1084cb3240cb3041cb3240cb1082cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1082cb3240cb3081cb3250000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1063cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1084cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1083cb3240cb3061cb3240cb1062cb3240cb3061cb3260cb1095cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1083cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1084cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb1083cb1083cb1083cb1082cb1082cb1082cb1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_256 : Covered 19 12 5 256 128 :=
  chunk (w := 0xcb3270000000cb3270cb3071cb3270000000cb3270cb3071cb3270cb1072cb3270cb3071cb3270000000cb3240cb3041cb3240cb1072cb3240cb3071cb3240cb1073cb3240cb3071cb3240cb1072cb3240cb3071cb3270000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1072cb3250cb3051cb3250cb1094cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1063cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1094cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb3240cb3061cb3240cb1062cb3240cb3061cb3260cb1095cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1094cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1093cb1093cb1093cb1093cb1072cb1072cb1072cb1072) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_384 : Covered 19 12 5 384 128 :=
  chunk (w := 0xcb3290000000000000000000cb3290000000cb3290cb3091cb3290000000000000000000cb3240000000cb3240cb3091cb3240000000cb5230cb3091cb3240cb1092cb3240cb3091cb3290000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1092cb3250cb3051cb3250000000cb3240cb3041cb3240cb1092cb3240cb3051cb3240cb1093cb3240cb3051cb3240cb1092cb3240cb3091cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1093cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1093cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1094cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1093cb3240cb3051cb3240cb1092cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_512 : Covered 19 12 5 512 128 :=
  chunk (w := 0xcb3270000000cb3270cb3071cb3270000000cb3270cb3071cb3270cb1072cb3270cb3071cb3270000000cb3240cb3041cb3240cb1072cb3240cb3071cb3240cb1073cb3240cb3071cb3240cb1072cb3240cb3071cb3270000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1072cb3250cb3051cb3250cb1084cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1063cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1084cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb3240cb3061cb3240cb1062cb3240cb3061cb3260c910a5cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1062cb3250cb3051cb3250c910a4cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb1083cb1083cb1083cb1072cb1072cb1072cb1072) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_640 : Covered 19 12 5 640 128 :=
  chunk (w := 0xcb3280000000000000000000cb3280000000cb3280cb3081cb3280000000000000000000cb3240000000cb3240cb3081cb3240000000cb5230cb3081cb3240cb1082cb3240cb3081cb3280000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1082cb3250cb3051cb3250000000cb3240cb3041cb3240cb1082cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1082cb3240cb3081cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1083cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1083cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1084cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1082cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_768 : Covered 19 12 5 768 128 :=
  chunk (w := 0xcb3270000000000000000000cb3270000000cb3270cb3071cb3270000000000000000000cb3240000000cb3240cb3071cb3240000000cb5230cb3071cb3240cb1072cb3240cb3071cb3270000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1072cb3250cb3051cb3250000000cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1062cb3250cb3051cb3250c910a4cb3240cb3041cb3240cb1062cb3240cb3051cb3240c910a3cb3240cb3051cb3240cb1072cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_896 : Covered 19 12 5 896 128 :=
  chunk (w := 0xc932a0000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240c930a1c932a0000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb5230cb3051cb3240c910a2cb3240c910a2cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb5230cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240c910a3cb3240cb3051cb3240c910a2cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_1024 : Covered 19 12 5 1024 128 :=
  chunk (w := 0xcb3270000000cb3270cb3071cb3270000000cb3270cb3071cb3270cb1072cb3270cb3071cb3270000000cb3240cb3041cb3240cb1072cb3240cb3071cb3240cb1073cb3240cb3071cb3240cb1072cb3240cb3071cb3270000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1072cb3250cb3051cb3250cb1084cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1063cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1084cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb3240cb3061cb3240cb1062cb3240cb3061cb3260a910b5cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1094cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb1083cb1083cb1083cb1072cb1072cb1072cb1072) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_1152 : Covered 19 12 5 1152 128 :=
  chunk (w := 0xcb3280000000000000000000cb3280000000cb3280cb3081cb3280000000000000000000cb3240000000cb3240cb3081cb3240000000cb5230cb3081cb3240cb1082cb3240cb3081cb3280000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1082cb3250cb3051cb3250000000cb3240cb3041cb3240cb1082cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1082cb3240cb3081cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1083cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1083cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1084cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1082cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_1280 : Covered 19 12 5 1280 128 :=
  chunk (w := 0xcb3270000000000000000000cb3270000000cb3270cb3071cb3270000000000000000000cb3240000000cb3240cb3071cb3240000000cb5230cb3071cb3240cb1072cb3240cb3071cb3270000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1072cb3250cb3051cb3250000000cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1094cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1093cb3240cb3051cb3240cb1072cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_1408 : Covered 19 12 5 1408 128 :=
  chunk (w := 0xcb3290000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3091cb3290000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb5230cb3051cb3240cb1092cb3240cb3091cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb5230cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1093cb3240cb3051cb3240cb1092cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_1536 : Covered 19 12 5 1536 128 :=
  chunk (w := 0xcb3270000000000000000000cb3270000000cb3270cb3071cb3270000000000000000000cb3240000000cb3240cb3071cb3240000000cb5230cb3071cb3240cb1072cb3240cb3071cb3270000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1072cb3250cb3051cb3250000000cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1062cb3250cb3051cb3250a910b4cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1072cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_1664 : Covered 19 12 5 1664 128 :=
  chunk (w := 0xcb3280000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3081cb3280000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb5230cb3051cb3240cb1082cb3240cb3081cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb5230cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1082cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_1792 : Covered 19 12 5 1792 128 :=
  chunk (w := 0xcb3270000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3071cb3270000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb5230cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb5230cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240a910b3cb3240cb3051cb3240cb1072cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_1920 : Covered 19 12 5 1920 128 :=
  chunk (w := 0xa932b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3250000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240a910b2cb3250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3260000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3061cb3260000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb5230cb3051cb3240a910b2cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_2048 : Covered 19 12 5 2048 128 :=
  chunk (w := 0xcb3270000000cb3270cb3071cb3270000000cb3270cb3071cb3270cb1072cb3270cb3071cb3270000000cb3240cb3041cb3240cb1072cb3240cb3071cb3240cb1073cb3240cb3071cb3240cb1072cb3240cb3071cb3270000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1072cb3250cb3051cb3250cb1084cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb1073cb1073cb1073cb1072cb1072cb1072cb1072000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1063cb3260cb3061cb3260cb1062cb3260cb3061cb3260cb1084cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb1073cb1073cb1073cb1062cb1062cb1062cb1062c910a5cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb1073cb1073cb1073cb1062cb1062cb1062cb1062cb1094cb1094cb1094cb1094cb1062cb1062cb1062cb1062cb1083cb1083cb1083cb1083cb1072cb1072cb1072cb1072) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_2176 : Covered 19 12 5 2176 128 :=
  chunk (w := 0xcb3280000000000000000000cb3280000000cb3280cb3081cb3280000000000000000000cb3240000000cb3240cb3081cb3240000000cb3240cb3081cb3240cb1082cb3240cb3081cb3280000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1082cb3250cb3051cb3250000000cb3240cb3041cb3240cb1082cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1082cb3240cb3081cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1083cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1083cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1084cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb1083cb1083cb1083cb1082cb1082cb1082cb1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_2304 : Covered 19 12 5 2304 128 :=
  chunk (w := 0xcb3270000000000000000000cb3270000000cb3270cb3071cb3270000000000000000000cb3240000000cb3240cb3071cb3240000000cb3240cb3071cb3240cb1072cb3240cb3071cb3270000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1072cb3250cb3051cb3250000000cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1094cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1093cb1093cb1093cb1093cb1072cb1072cb1072cb1072) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_2432 : Covered 19 12 5 2432 128 :=
  chunk (w := 0xcb3290000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3091cb3290000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240cb1092cb3240cb3091cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1093cb3240cb3051cb3240cb1092cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_2560 : Covered 19 12 5 2560 128 :=
  chunk (w := 0xcb3270000000000000000000cb3270000000cb3270cb3071cb3270000000000000000000cb3240000000cb3240cb3071cb3240000000cb3240cb3071cb3240cb1072cb3240cb3071cb3270000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1072cb3250cb3051cb3250000000cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1062cb3250cb3051cb3250c910a4cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb1083cb1083cb1083cb1072cb1072cb1072cb1072) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_2688 : Covered 19 12 5 2688 128 :=
  chunk (w := 0xcb3280000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3081cb3280000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240cb1082cb3240cb3081cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1082cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_2816 : Covered 19 12 5 2816 128 :=
  chunk (w := 0xcb3270000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3071cb3270000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240c910a3cb3240cb3051cb3240cb1072cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_2944 : Covered 19 12 5 2944 128 :=
  chunk (w := 0xc932a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3250000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240c910a2cb3250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3260000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3061cb3260000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240c910a2cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_3072 : Covered 19 12 5 3072 128 :=
  chunk (w := 0xcb3270000000000000000000cb3270000000cb3270cb3071cb3270000000000000000000cb3240000000cb3240cb3071cb3240000000cb3240cb3071cb3240cb1072cb3240cb3071cb3270000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1072cb3250cb3051cb3250000000cb3240cb3041cb3240cb1072cb3240cb3051cb3240cb1073cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000cb3260000000cb3260cb3061cb3260000000cb3260cb3061cb3260cb1062cb3260cb3061cb3260000000cb3240cb3041cb3240cb1062cb3240cb3061cb3240cb1073cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000cb3250cb3051cb3250cb1052cb3250cb3051cb3250cb1073cb3250cb3051cb3250cb1062cb3250cb3051cb3250cb1094cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb1083cb1083cb1083cb1072cb1072cb1072cb1072) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_3200 : Covered 19 12 5 3200 128 :=
  chunk (w := 0xcb3280000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3081cb3280000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240cb1082cb3240cb3081cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1082cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_3328 : Covered 19 12 5 3328 128 :=
  chunk (w := 0xcb3270000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3071cb3270000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1093cb3240cb3051cb3240cb1072cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_3456 : Covered 19 12 5 3456 128 :=
  chunk (w := 0xcb3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3250000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3091cb3250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3260000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3061cb3260000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240cb1092cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_3584 : Covered 19 12 5 3584 128 :=
  chunk (w := 0xcb3270000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3071cb3270000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240cb1072cb3240cb3071cb3250000000000000000000000000000000000000000000cb3260000000000000000000cb3260000000cb3260cb3061cb3260000000000000000000cb3240000000cb3240cb3061cb3240000000cb3240cb3061cb3240cb1062cb3240cb3061cb3260000000000000000000cb3250000000cb3250cb3051cb3250000000cb3250cb3051cb3250cb1062cb3250cb3051cb3250000000cb3240cb3041cb3240cb1062cb3240cb3051cb3240cb1083cb3240cb3051cb3240cb1072cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_3712 : Covered 19 12 5 3712 128 :=
  chunk (w := 0xcb3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3250000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3081cb3250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3260000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3061cb3260000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240cb1082cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_3840 : Covered 19 12 5 3840 128 :=
  chunk (w := 0xcb3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3250000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3071cb3250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3260000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3061cb3260000000000000000000000000000000000000000000cb3250000000000000000000cb3250000000cb3250cb3051cb3250000000000000000000cb3240000000cb3240cb3051cb3240000000cb3240cb3051cb3240cb1072cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_12_5_3968 : Covered 19 12 5 3968 128 :=
  chunk (w := 0xcb3250000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cb3250000000000000000000000000000000000000000000cb3240000000000000000000cb3240000000cb3240cb3061cb3250) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem gaps19_12_5 : Covered 19 12 5 0 4096 :=
  (join (b := 2048) (c := 2048) (join (b := 1024) (c := 1024) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_12_5_0 gaps19_12_5_128) (join (b := 128) (c := 128) gaps19_12_5_256 gaps19_12_5_384)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_12_5_512 gaps19_12_5_640) (join (b := 128) (c := 128) gaps19_12_5_768 gaps19_12_5_896))) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_12_5_1024 gaps19_12_5_1152) (join (b := 128) (c := 128) gaps19_12_5_1280 gaps19_12_5_1408)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_12_5_1536 gaps19_12_5_1664) (join (b := 128) (c := 128) gaps19_12_5_1792 gaps19_12_5_1920)))) (join (b := 1024) (c := 1024) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_12_5_2048 gaps19_12_5_2176) (join (b := 128) (c := 128) gaps19_12_5_2304 gaps19_12_5_2432)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_12_5_2560 gaps19_12_5_2688) (join (b := 128) (c := 128) gaps19_12_5_2816 gaps19_12_5_2944))) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_12_5_3072 gaps19_12_5_3200) (join (b := 128) (c := 128) gaps19_12_5_3328 gaps19_12_5_3456)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_12_5_3584 gaps19_12_5_3712) (join (b := 128) (c := 128) gaps19_12_5_3840 gaps19_12_5_3968)))))

end SunGaps
end

-- SunGap19P5
section
namespace SunGaps

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_0 : Covered 19 13 6 0 128 :=
  chunk (w := 0xdc3270000000dc3270dc3071dc3270000000dc3270dc3071dc3270dc1072dc3270dc3071dc3270000000dc3240dc3071dc3240dc1072dc3240dc3071dc3270dc1073dc3240dc3071dc3270dc1072dc3270dc3071dc3270000000dc3250dc3051dc3250dc1072dc3250dc3051dc3250dc1073dc3250dc3051dc3250dc1072dc3250dc3071dc3250dc1094dc3240dc3051dc3240dc1072dc3240dc3071dc3250dc1083dc1083dc1083dc1083dc1072dc1072dc1072dc1072000000dc3260dc3061dc3260dc1062dc3260dc3061dc3260dc1073dc3260dc3061dc3260dc1062dc3260dc3061dc3260dc1094dc3240dc3061dc3240dc1062dc3240dc3061dc3260dc1083dc1083dc1083dc1083dc1072dc1072dc1072dc1072da10b5dc3250dc3051dc3250dc1062dc3250dc3051dc3250dc1083dc1083dc1083dc1083dc1072dc1072dc1072dc1072dc10a4dc10a4dc10a4dc10a4dc1072dc1072dc1072dc1072dc1093dc1093dc1093dc1093dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_128 : Covered 19 13 6 128 128 :=
  chunk (w := 0xdc3280000000000000000000dc3280000000dc3280dc3081dc3280000000000000000000dc3240000000dc3240dc3081dc3280000000dc3240dc3081dc3280dc1082dc3280dc3081dc3280000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1082dc3250dc3081dc3250000000dc3240dc3051dc3240dc1082dc3240dc3081dc3250dc1083dc3240dc3081dc3250dc1082dc3250dc3081dc3280000000000000000000dc3260000000dc3260dc3061dc3260000000dc3260dc3061dc3260dc1062dc3260dc3061dc3260000000dc3240dc3061dc3240dc1062dc3240dc3061dc3260dc1083dc3240dc3061dc3260dc1082dc3260dc3061dc3260000000dc3250dc3051dc3250dc1062dc3250dc3051dc3250dc1083dc3250dc3051dc3250dc1082dc3250dc3061dc3250dc1094dc3240dc3051dc3240dc1082dc3240dc3061dc3250dc1083dc1083dc1083dc1083dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_256 : Covered 19 13 6 256 128 :=
  chunk (w := 0xdc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000dc3240000000dc3240dc3071dc3270000000dc3240dc3071dc3270dc1072dc3270dc3071dc3270000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3071dc3250000000dc3240dc3051dc3240dc1072dc3240dc3071dc3250dc1093dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000dc3260000000dc3260dc3061dc3260000000dc3260dc3061dc3260dc1062dc3260dc3061dc3260000000dc3240dc3061dc3240dc1062dc3240dc3061dc3260dc1093dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000dc3250dc3051dc3250dc1062dc3250dc3051dc3250dc1093dc3250dc3051dc3250dc1072dc3250dc3061dc3250dc1094dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc1093dc1093dc1093dc1093dc1092dc1092dc1092dc1092) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_384 : Covered 19 13 6 384 128 :=
  chunk (w := 0xdc3290000000000000000000000000000000000000000000dc3290000000000000000000dc3290000000dc3290dc3091dc3290000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3091dc3250000000000000000000dc3240000000dc3240dc3091dc3250000000dc3240dc3091dc3250dc1092dc3250dc3091dc3290000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1092dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1092dc3250dc3061dc3250000000dc3240dc3051dc3240dc1092dc3240dc3061dc3250dc1093dc3240dc3061dc3250dc1092dc3250dc3091dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_512 : Covered 19 13 6 512 128 :=
  chunk (w := 0xdc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000dc3240000000dc3240dc3071dc3270000000dc3240dc3071dc3270dc1072dc3270dc3071dc3270000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3071dc3250000000dc3240dc3051dc3240dc1072dc3240dc3071dc3250dc1083dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000dc3260000000dc3260dc3061dc3260000000dc3260dc3061dc3260dc1062dc3260dc3061dc3260000000dc3240dc3061dc3240dc1062dc3240dc3061dc3260dc1083dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000dc3250dc3051dc3250dc1062dc3250dc3051dc3250dc1083dc3250dc3051dc3250dc1072dc3250dc3061dc3250dc10a4dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc10a3dc10a3dc10a3dc10a3dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_640 : Covered 19 13 6 640 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000dc3280000000000000000000dc3280000000dc3280dc3081dc3280000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3250000000000000000000dc3240000000dc3240dc3081dc3250000000dc3240dc3081dc3250dc1082dc3250dc3081dc3280000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1082dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1082dc3250dc3061dc3250000000dc3240dc3051dc3240dc1082dc3240dc3061dc3250dc1083dc3240dc3061dc3250dc1082dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_768 : Covered 19 13 6 768 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc10a3dc3240dc3061dc3250dc10a2dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_896 : Covered 19 13 6 896 128 :=
  chunk (w := 0xdc32a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc30a1dc32a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc10a2dc3250dc30a1dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_1024 : Covered 19 13 6 1024 128 :=
  chunk (w := 0xdc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000dc3240000000dc3240dc3071dc3270000000dc3240dc3071dc3270dc1072dc3270dc3071dc3270000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3071dc3250000000dc3240dc3051dc3240dc1072dc3240dc3071dc3250dc1083dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000dc3260000000dc3260dc3061dc3260000000dc3260dc3061dc3260dc1062dc3260dc3061dc3260000000dc3240dc3061dc3240dc1062dc3240dc3061dc3260dc1083dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000dc3250dc3051dc3250dc1062dc3250dc3051dc3250dc1083dc3250dc3051dc3250dc1072dc3250dc3061dc3250da10b4dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc1093dc1093dc1093dc1093dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_1152 : Covered 19 13 6 1152 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000dc3280000000000000000000dc3280000000dc3280dc3081dc3280000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3250000000000000000000dc3240000000dc3240dc3081dc3250000000dc3240dc3081dc3250dc1082dc3250dc3081dc3280000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1082dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1082dc3250dc3061dc3250000000dc3240dc3051dc3240dc1082dc3240dc3061dc3250dc1083dc3240dc3061dc3250dc1082dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_1280 : Covered 19 13 6 1280 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc1093dc3240dc3061dc3250dc1092dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_1408 : Covered 19 13 6 1408 128 :=
  chunk (w := 0xdc3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3091dc3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1092dc3250dc3091dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_1536 : Covered 19 13 6 1536 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250da10b3dc3240dc3061dc3250dc1082dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_1664 : Covered 19 13 6 1664 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_1792 : Covered 19 13 6 1792 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250da10b2dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_1920 : Covered 19 13 6 1920 128 :=
  chunk (w := 0xda32b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250da10b2dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_2048 : Covered 19 13 6 2048 128 :=
  chunk (w := 0xdc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000dc3240000000dc3240dc3071dc3270000000dc3240dc3071dc3270dc1072dc3270dc3071dc3270000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3071dc3250000000dc3240dc3051dc3240dc1072dc3240dc3071dc3250dc1083dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000dc3260000000dc3260dc3061dc3260000000dc3260dc3061dc3260dc1062dc3260dc3061dc3260000000dc3240dc3061dc3240dc1062dc3240dc3061dc3260dc1083dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000dc3250dc3051dc3250dc1062dc3250dc3051dc3250dc1083dc3250dc3051dc3250dc1072dc3250dc3061dc3250dc10a4dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc1093dc1093dc1093dc1093dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_2176 : Covered 19 13 6 2176 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000dc3280000000000000000000dc3280000000dc3280dc3081dc3280000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3250000000000000000000dc3240000000dc3240dc3081dc3250000000dc3240dc3081dc3250dc1082dc3250dc3081dc3280000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1082dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1082dc3250dc3061dc3250000000dc3240dc3051dc3240dc1082dc3240dc3061dc3250dc1083dc3240dc3061dc3250dc1082dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_2304 : Covered 19 13 6 2304 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc1093dc3240dc3061dc3250dc1092dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_2432 : Covered 19 13 6 2432 128 :=
  chunk (w := 0xdc3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3091dc3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1092dc3250dc3091dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_2560 : Covered 19 13 6 2560 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc10a3dc3240dc3061dc3250dc1082dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_2688 : Covered 19 13 6 2688 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_2816 : Covered 19 13 6 2816 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc10a2dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_2944 : Covered 19 13 6 2944 128 :=
  chunk (w := 0xdc32a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc30a1dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_3072 : Covered 19 13 6 3072 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc1093dc3240dc3061dc3250dc1082dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_3200 : Covered 19 13 6 3200 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_3328 : Covered 19 13 6 3328 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1092dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_3456 : Covered 19 13 6 3456 128 :=
  chunk (w := 0xdc3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3091dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_3584 : Covered 19 13 6 3584 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_3712 : Covered 19 13 6 3712 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_3840 : Covered 19 13 6 3840 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_3968 : Covered 19 13 6 3968 128 :=
  chunk (w := 0xdc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_4096 : Covered 19 13 6 4096 128 :=
  chunk (w := 0xdc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000dc3240000000dc3240dc3071dc3270000000dc3240dc3071dc3270dc1072dc3270dc3071dc3270000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3071dc3250000000dc3240dc3051dc3240dc1072dc3240dc3071dc3250dc1083dc1083dc1083dc1083dc1072dc1072dc1072dc1072000000000000000000dc3260000000dc3260dc3061dc3260000000dc3260dc3061dc3260dc1062dc3260dc3061dc3260000000dc3240dc3061dc3240dc1062dc3240dc3061dc3260dc1083dc1083dc1083dc1083dc1072dc1072dc1072dc1072000000dc3250dc3051dc3250dc1062dc3250dc3051dc3250dc1083dc1083dc1083dc1083dc1072dc1072dc1072dc1072dc10a4dc10a4dc10a4dc10a4dc1072dc1072dc1072dc1072dc1093dc1093dc1093dc1093dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_4224 : Covered 19 13 6 4224 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000dc3280000000000000000000dc3280000000dc3280dc3081dc3280000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3250000000000000000000dc3240000000dc3240dc3081dc3250000000dc3240dc3081dc3250dc1082dc3250dc3081dc3280000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1082dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1082dc3250dc3061dc3250000000dc3240dc3051dc3240dc1082dc3240dc3061dc3250dc1083dc1083dc1083dc1083dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_4352 : Covered 19 13 6 4352 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc1093dc1093dc1093dc1093dc1092dc1092dc1092dc1092) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_4480 : Covered 19 13 6 4480 128 :=
  chunk (w := 0xdc3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3091dc3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1092dc3250dc3091dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_4608 : Covered 19 13 6 4608 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc10a3dc10a3dc10a3dc10a3dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_4736 : Covered 19 13 6 4736 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_4864 : Covered 19 13 6 4864 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc10a2dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_4992 : Covered 19 13 6 4992 128 :=
  chunk (w := 0xdc32a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc30a1dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_5120 : Covered 19 13 6 5120 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc1093dc1093dc1093dc1093dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_5248 : Covered 19 13 6 5248 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_5376 : Covered 19 13 6 5376 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1092dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_5504 : Covered 19 13 6 5504 128 :=
  chunk (w := 0xdc3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3091dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_5632 : Covered 19 13 6 5632 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_5760 : Covered 19 13 6 5760 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_5888 : Covered 19 13 6 5888 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_6016 : Covered 19 13 6 6016 128 :=
  chunk (w := 0xdc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_6144 : Covered 19 13 6 6144 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000dc3270000000000000000000dc3270000000dc3270dc3071dc3270000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3250000000000000000000dc3240000000dc3240dc3071dc3250000000dc3240dc3071dc3250dc1072dc3250dc3071dc3270000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000dc3240000000dc3240dc3061dc3260000000dc3240dc3061dc3260dc1072dc3260dc3061dc3260000000000000000000dc3250000000dc3250dc3051dc3250000000dc3250dc3051dc3250dc1072dc3250dc3061dc3250000000dc3240dc3051dc3240dc1072dc3240dc3061dc3250dc1093dc1093dc1093dc1093dc1082dc1082dc1082dc1082) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_6272 : Covered 19 13 6 6272 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_6400 : Covered 19 13 6 6400 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1092dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_6528 : Covered 19 13 6 6528 128 :=
  chunk (w := 0xdc3290000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3091dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_6656 : Covered 19 13 6 6656 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_6784 : Covered 19 13 6 6784 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_6912 : Covered 19 13 6 6912 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_7040 : Covered 19 13 6 7040 128 :=
  chunk (w := 0xdc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_7168 : Covered 19 13 6 7168 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000dc3260000000000000000000dc3260000000dc3260dc3061dc3260000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3061dc3250000000000000000000dc3240000000dc3240dc3061dc3250000000dc3240dc3061dc3250dc1082dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_7296 : Covered 19 13 6 7296 128 :=
  chunk (w := 0xdc3280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3081dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_7424 : Covered 19 13 6 7424 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_7552 : Covered 19 13 6 7552 128 :=
  chunk (w := 0xdc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_7680 : Covered 19 13 6 7680 128 :=
  chunk (w := 0xdc3270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000dc3250000000000000000000000000000000000000000000dc3250000000000000000000dc3250000000dc3250dc3071dc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_7808 : Covered 19 13 6 7808 128 :=
  chunk (w := 0xdc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_7936 : Covered 19 13 6 7936 128 :=
  chunk (w := 0xdc3260) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
private theorem gaps19_13_6_8064 : Covered 19 13 6 8064 128 :=
  chunk (w := 0x0) (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 32000 in
theorem gaps19_13_6 : Covered 19 13 6 0 8192 :=
  (join (b := 4096) (c := 4096) (join (b := 2048) (c := 2048) (join (b := 1024) (c := 1024) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_0 gaps19_13_6_128) (join (b := 128) (c := 128) gaps19_13_6_256 gaps19_13_6_384)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_512 gaps19_13_6_640) (join (b := 128) (c := 128) gaps19_13_6_768 gaps19_13_6_896))) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_1024 gaps19_13_6_1152) (join (b := 128) (c := 128) gaps19_13_6_1280 gaps19_13_6_1408)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_1536 gaps19_13_6_1664) (join (b := 128) (c := 128) gaps19_13_6_1792 gaps19_13_6_1920)))) (join (b := 1024) (c := 1024) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_2048 gaps19_13_6_2176) (join (b := 128) (c := 128) gaps19_13_6_2304 gaps19_13_6_2432)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_2560 gaps19_13_6_2688) (join (b := 128) (c := 128) gaps19_13_6_2816 gaps19_13_6_2944))) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_3072 gaps19_13_6_3200) (join (b := 128) (c := 128) gaps19_13_6_3328 gaps19_13_6_3456)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_3584 gaps19_13_6_3712) (join (b := 128) (c := 128) gaps19_13_6_3840 gaps19_13_6_3968))))) (join (b := 2048) (c := 2048) (join (b := 1024) (c := 1024) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_4096 gaps19_13_6_4224) (join (b := 128) (c := 128) gaps19_13_6_4352 gaps19_13_6_4480)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_4608 gaps19_13_6_4736) (join (b := 128) (c := 128) gaps19_13_6_4864 gaps19_13_6_4992))) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_5120 gaps19_13_6_5248) (join (b := 128) (c := 128) gaps19_13_6_5376 gaps19_13_6_5504)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_5632 gaps19_13_6_5760) (join (b := 128) (c := 128) gaps19_13_6_5888 gaps19_13_6_6016)))) (join (b := 1024) (c := 1024) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_6144 gaps19_13_6_6272) (join (b := 128) (c := 128) gaps19_13_6_6400 gaps19_13_6_6528)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_6656 gaps19_13_6_6784) (join (b := 128) (c := 128) gaps19_13_6_6912 gaps19_13_6_7040))) (join (b := 512) (c := 512) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_7168 gaps19_13_6_7296) (join (b := 128) (c := 128) gaps19_13_6_7424 gaps19_13_6_7552)) (join (b := 256) (c := 256) (join (b := 128) (c := 128) gaps19_13_6_7680 gaps19_13_6_7808) (join (b := 128) (c := 128) gaps19_13_6_7936 gaps19_13_6_8064))))))

end SunGaps
end

-- SunStrong19
section
namespace SunSpacing
open SunGaps

def Strong19 (z : Pattern) : Prop :=
  z.k=19 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
    (z.D₀ + 2*z.s + 2*z.P + 2 ≤ z.k ∨ Extra z ∨
      (z.s = 1 ∨ z.s = 2) ∧
        (z.P=7 ∧ z.D₀≤3 ∨ z.P=6 ∧ z.D₀≤5 ∨ z.P=5 ∧ z.D₀≤6)) ∧
    2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

instance (z : Pattern) : Decidable (Strong19 z) := by unfold Strong19; infer_instance

theorem strong19 {z : Pattern} (ok : Strong19 z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i<z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 17 ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  obtain ⟨hk,positive,adj,space,budget⟩ := ok
  have ready : z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z ∨
       z.P+8 ≤ z.k ∧ (z.s = 1 ∨ z.s = 2) ∧ ∃ d, z.D₀ ≤ d ∧ Covered z.k (z.k-z.P-1) d 0 (2^(z.k-z.P-1)) := by
    rcases space with normal|extra|⟨step,profile⟩
    · exact Or.inl normal
    · exact Or.inr (Or.inl extra)
    · refine Or.inr (Or.inr ⟨by omega,step,?_⟩)
      rw [hk]
      rcases profile with ⟨h,b⟩|⟨h,b⟩|⟨h,b⟩ <;> rw [h]
      · exact ⟨3,b,gaps19_11_3⟩
      · exact ⟨5,b,gaps19_12_5⟩
      · exact ⟨6,b,gaps19_13_6⟩
  obtain ⟨xs,p,D,len,sp,lo,hi,room,all⟩ := place positive adj ready budget nd inBounds few
  exact ⟨xs,p,D,len,sp,lo,by omega,room,all⟩

end SunSpacing
end

-- SunEnvelope
section
namespace SunAffine

set_option maxHeartbeats 2000000 in
def spanWidth (m : Step) : ℚ := (m.y.i : ℚ)-m.x.i

set_option maxHeartbeats 2000000 in
structure Guard (f : Region) (m : Step) (t c : ℚ) : Prop where
  mass : 0 ≤ f.minMass
  cap : f.minMass ≤ f.cap
  ordered : f.low ≤ f.high
  width : 0 < spanWidth m
  share : 0 ≤ t
  slack : t ≤ 1
  reserve : 0 ≤ m.ρ
  lower : t*spanWidth m ≤ f.low-m.x.i
  upper : t*spanWidth m ≤ (m.y.i : ℚ)-f.high
  order : m.L ≤ m.U
  left : (m.y.i : ℚ)-m.L ≤ c*spanWidth m
  right : m.U-m.x.i ≤ c*spanWidth m
  minX : 1 ≤ m.x.lo
  minY : 1 ≤ m.y.lo
  lowX : m.x.lo ≤ 1+t*f.minMass-c*m.ρ
  lowY : m.y.lo ≤ 1+t*f.minMass-c*m.ρ
  maxes :
    (1+(f.cap : ℚ) ≤ m.x.hi ∧ 1+(f.cap : ℚ) ≤ m.y.hi) ∨
    ((m.x.i : ℚ) ≤ m.L ∧ m.U ≤ m.y.i ∧
      1+(1-t)*f.cap ≤ m.x.hi ∧ 1+(1-t)*f.cap ≤ m.y.hi)

set_option maxHeartbeats 2000000 in
private theorem lowBound {t c A R ρ D M H L : ℚ} (hD : 0 < D)
    (ha : 0 ≤ A) (hr : A ≤ R) (ht : 0 ≤ t) (hp : 0 ≤ ρ)
    (hM : t*D ≤ M) (hH : H ≤ c*D) (hL : L ≤ 1+t*A-c*ρ) :
    L ≤ 1 + (M*R-H*ρ)/D := by
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ hD).mpr
  have u := mul_le_mul hM hr ha ((mul_nonneg ht hD.le).trans hM)
  have v := mul_le_mul_of_nonneg_right hH hp
  have w := mul_le_mul_of_nonneg_right hL hD.le
  linarith only [u,v,w]

set_option maxHeartbeats 2000000 in
private theorem highBound {t A R ρ D M H : ℚ} (hD : 0 < D)
    (hR : 0 ≤ R) (hr : R ≤ A) (ht : t ≤ 1) (hp : 0 ≤ ρ)
    (hM : M ≤ (1-t)*D) (hH : 0 ≤ H) :
    1 + (M*R-H*ρ)/D ≤ 1+(1-t)*A := by
  apply add_le_add_right
  apply (div_le_iff₀ hD).mpr
  have u := mul_le_mul hM hr hR (mul_nonneg (sub_nonneg.mpr ht) hD.le)
  linarith only [u,mul_nonneg hH hp]

set_option maxHeartbeats 2000000 in
theorem Guard.corner {f : Region} {m : Step} {t c R μ θ : ℚ} (g : Guard f m t c)
    (ra : f.minMass ≤ R) (rb : R ≤ f.cap) (ml : f.low ≤ μ) (mu : μ ≤ f.high)
    (tl : m.L ≤ θ) (tu : θ ≤ m.U) :
    ∃ z w, Ideal m R (μ*R) (θ*m.ρ) z w := by
  let p : ℚ := m.x.i
  let q : ℚ := m.y.i
  let z : ℚ := 1+((q-μ)*R-(q-θ)*m.ρ)/spanWidth m
  let w : ℚ := 1+((μ-p)*R-(θ-p)*m.ρ)/spanWidth m
  have dz := g.width.ne'
  have tm : t*spanWidth m ≤ q-μ := g.upper.trans (sub_le_sub_left mu _)
  have tn : t*spanWidth m ≤ μ-p := g.lower.trans (sub_le_sub_right ml _)
  have lo : m.x.lo ≤ z := lowBound g.width g.mass ra g.share g.reserve tm
    ((sub_le_sub_left tl _).trans g.left) g.lowX
  have lw : m.y.lo ≤ w := lowBound g.width g.mass ra g.share g.reserve tn
    ((sub_le_sub_right tu _).trans g.right) g.lowY
  have sum : z+w = R+2-m.ρ := by
    dsimp [z,w,p,q]
    field_simp
    unfold spanWidth
    ring
  have hn : z ≤ m.x.hi ∧ w ≤ m.y.hi := by
    rcases g.maxes with ⟨a,b⟩|⟨a,b,h,k⟩
    · constructor
      · exact le_trans (by linarith only [sum,g.minY,lw,rb,g.reserve]) a
      · exact le_trans (by linarith only [sum,g.minX,lo,rb,g.reserve]) b
    · have D : spanWidth m = q-p := rfl
      constructor
      · apply le_trans _ h
        exact highBound g.width (g.mass.trans ra) rb g.slack g.reserve
          (by linarith only [D,tn]) (sub_nonneg.mpr (tu.trans b))
      · apply le_trans _ k
        exact highBound g.width (g.mass.trans ra) rb g.slack g.reserve
          (by linarith only [D,tm]) (sub_nonneg.mpr (a.trans tl))
  refine ⟨z,w,⟨lo,hn.1⟩,⟨lw,hn.2⟩,sum,?_⟩
  dsimp [z,w,p,q]
  field_simp
  unfold spanWidth
  ring

set_option maxHeartbeats 2000000 in
theorem Guard.endpoints {f : Region} {m : Step} {t c θ : ℚ} (g : Guard f m t c)
    (tl : m.L ≤ θ) (tu : θ ≤ m.U) : Corners f m (θ*m.ρ) :=
  ⟨g.corner le_rfl g.cap le_rfl g.ordered tl tu,
   g.corner g.cap le_rfl le_rfl g.ordered tl tu,
   g.corner le_rfl g.cap g.ordered le_rfl tl tu,
   g.corner g.cap le_rfl g.ordered le_rfl tl tu⟩

end SunAffine
end

-- SunGeometry
section
namespace SunGeo
open SunSpacing SunAffine

set_option maxHeartbeats 1700000 in
structure Head where
  cap : ℕ
  minimum : ℚ
  trim : ℚ

set_option maxHeartbeats 1700000 in
def w (x : SunSpacing.Pair) : ℚ := (x.q : ℚ)-x.p

set_option maxHeartbeats 1700000 in
def frame (h : Head) (x : SunSpacing.Pair) : Region :=
  ⟨h.minimum,h.cap,(x.p : ℚ)+h.trim*w x,(x.q : ℚ)-h.trim*w x⟩

set_option maxHeartbeats 1700000 in
def incoming (z : Pattern) (j : ℕ) (h : Head) (x : SunSpacing.Pair) : Region :=
  frame h (if j=0 then ⟨0,z.k-1⟩ else x)

set_option maxHeartbeats 1700000 in
def Directed (z : Pattern) (j : ℕ) (x y : SunSpacing.Pair) : Prop :=
  if j < z.s then Zone z (j+1) y ∧ x.p < y.p ∧ y.q < x.q
  else z.s ≤ y.p ∧ y.p ≤ x.p ∧ x.q ≤ y.q ∧ y.q+z.s < z.k

set_option maxHeartbeats 1700000 in
theorem follow {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair}
    (hy : Zone z (j+1) y) (link : Links z j x y) : Directed z j x y := by
  unfold Directed
  unfold Links at link
  split
  next e => exact ⟨hy,(if_pos e).mp link⟩
  next e =>
    rw [if_neg e] at link
    unfold Zone at hy
    omega

set_option maxHeartbeats 1700000 in
theorem endStep {z : Pattern} {j : ℕ} {x : SunSpacing.Pair}
    (hx : Zone z j x) (hj : z.s ≤ j) : Directed z j x x := by
  rw [Directed,if_neg (not_lt.mpr hj)]
  unfold Zone at hx
  omega

set_option maxHeartbeats 1700000 in
theorem width_pos {x : SunSpacing.Pair} (h : x.p < x.q) : 0 < w x :=
  sub_pos.mpr (by exact_mod_cast h)

set_option maxHeartbeats 1700000 in
theorem frame_bounds {x : SunSpacing.Pair} {h : Head} (ord : x.p < x.q)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1) :
    (x.p : ℚ) ≤ (frame h x).low ∧ (frame h x).low ≤ (frame h x).high ∧
      (frame h x).high ≤ x.q := by
  have m := mul_nonneg pos (width_pos ord).le
  have n := mul_le_mul_of_nonneg_right size (width_pos ord).le
  dsimp [frame]
  refine ⟨le_add_of_nonneg_right m,?_,sub_le_self _ m⟩
  unfold w at n ⊢
  linarith only [n]

set_option maxHeartbeats 1700000 in
def Accept (z : Pattern) (j : ℕ) (Q t : ℚ) : Prop :=
  if j=0 then
    t*(((z.k-1 : ℕ) : ℚ)-z.P) ≤ Q*(z.k-1 : ℕ)-z.P
  else t ≤ Q

set_option maxHeartbeats 1700000 in
theorem shares {z : Pattern} {j : ℕ} {x : SunSpacing.Pair} {h : Head} {t : ℚ}
    (hs : 1 ≤ z.s) (hx : Zone z j x) (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1)
    (ht : 0 ≤ t) (small : t ≤ 1) (ok : Accept z j h.trim t) :
    (incoming z j h x).low ≤ (incoming z j h x).high ∧
      t*w x ≤ (incoming z j h x).low-x.p ∧
      t*w x ≤ (x.q : ℚ)-(incoming z j h x).high := by
  unfold incoming
  unfold Accept at ok
  by_cases first : j=0
  · subst j
    rw [if_pos rfl] at ok ⊢
    have ord : 0 < z.k-1 := by unfold Zone at hx; omega
    refine ⟨(frame_bounds (x := ⟨0,z.k-1⟩) ord pos size).2.1,?_,?_⟩
    · have b : (x.q : ℚ) ≤ (z.k-1 : ℕ) := by
        exact_mod_cast (by unfold Zone at hx; omega : x.q ≤ z.k-1)
      have a : (x.p : ℚ) ≤ z.P := by
        exact_mod_cast (by unfold Zone at hx; omega : x.p ≤ z.P)
      have e := mul_le_mul_of_nonneg_left b ht
      have f := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr a)
      simp only [w,frame,Nat.cast_zero,sub_zero,zero_add]
      linarith only [ok,e,f]
    · have a : ((z.k-1 : ℕ) : ℚ) ≤ x.q+(z.P : ℚ) := by
        exact_mod_cast (by unfold Zone at hx; omega : z.k-1 ≤ x.q+z.P)
      have e := mul_nonneg ht (Nat.cast_nonneg (α := ℚ) x.p)
      have f := mul_le_mul_of_nonneg_right small (sub_nonneg.mpr a)
      simp only [w,frame,Nat.cast_zero,sub_zero,zero_add]
      linarith only [ok,e,f]
  · rw [if_neg first] at ok ⊢
    have e := mul_le_mul_of_nonneg_right ok (width_pos hx.1).le
    refine ⟨(frame_bounds hx.1 pos size).2.1,?_,?_⟩ <;> dsimp [frame] <;> linarith only [e]

set_option maxHeartbeats 1700000 in
def Push (z : Pattern) (j : ℕ) (r : ℚ) : Prop :=
  0 ≤ r ∧ (j < z.s →
    if j+1 < z.s then
      (z.P : ℚ)+1 ≤ r*(z.k-1-2*(j+1)-z.P : ℕ)
    else ((z.k-1-2*j : ℕ) : ℚ)-z.g ≤ r*z.g)

set_option maxHeartbeats 1700000 in
theorem moves {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {r : ℚ}
    (hx : Zone z j x) (ny : Zone z (j+1) y)
    (ext : j < z.s) (push : Push z j r) :
    (y.p : ℚ)-x.p ≤ r*w y ∧ (x.q : ℚ)-y.q ≤ r*w y := by
  have move := push.2 ext
  unfold Zone at hx ny
  split at move
  · have span : ((z.k-1-2*(j+1)-z.P : ℕ) : ℚ) ≤ w y := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.k-1-2*(j+1)-z.P+y.p ≤ y.q)
    have m := move.trans (mul_le_mul_of_nonneg_left span push.1)
    constructor
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : y.p ≤ z.P+1+x.p)
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : x.q ≤ z.P+1+y.q)
  · have span : (z.g : ℚ) ≤ w y := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.g+y.p ≤ y.q)
    have m := move.trans (mul_le_mul_of_nonneg_left span push.1)
    constructor
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le]
      exact_mod_cast (by omega : y.p+z.g ≤ z.k-1-2*j+x.p)
    · refine le_trans ?_ m
      rw [sub_le_iff_le_add,sub_add_eq_add_sub,le_sub_iff_add_le]
      exact_mod_cast (by omega : x.q+z.g ≤ z.k-1-2*j+y.q)

set_option maxHeartbeats 1700000 in
theorem ordered {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair}
    (hx : Zone z j x) (rel : Directed z j x y) : y.p < y.q := by
  unfold Directed at rel
  split at rel
  · exact rel.1.1
  · have := hx.1;omega

set_option maxHeartbeats 1700000 in
theorem shift {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {r : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y) (push : Push z j r) :
    (y.p : ℚ)-x.p ≤ r*w y ∧ (x.q : ℚ)-y.q ≤ r*w y := by
  have pos := mul_nonneg push.1 (width_pos (ordered hx rel)).le
  unfold Directed at rel
  split at rel
  next e => exact moves hx rel.1 e push
  · exact ⟨le_trans (sub_nonpos.mpr (by exact_mod_cast rel.2.1)) pos,
      le_trans (sub_nonpos.mpr (by exact_mod_cast rel.2.2.1)) pos⟩

end SunGeo
end

-- SunDistances
section
namespace SunGeo
open SunSpacing SunAffine

set_option maxHeartbeats 1800000 in
def Limit (z : Pattern) (j : ℕ) (c : ℚ) : Prop :=
  if j < z.s then 1 ≤ c
  else 0 ≤ c ∧ ((z.k-1-2*z.s : ℕ) : ℚ) ≤ c*(z.g+2*(j-z.s) : ℕ)

set_option maxHeartbeats 1800000 in
theorem exterior {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head}
    (hx : Zone z j x) (rel : Directed z j x y) (outer : j < z.s)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1) :
    (x.p : ℚ) ≤ (frame h y).low ∧ (frame h y).high ≤ x.q := by
  obtain ⟨l,_,u⟩ := frame_bounds (ordered hx rel) pos size
  rw [Directed,if_pos outer] at rel
  exact ⟨le_trans (by exact_mod_cast rel.2.1.le) l,u.trans (by exact_mod_cast rel.2.2.le)⟩

set_option maxHeartbeats 1800000 in
theorem retention {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {c : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y) (bound : Limit z j c)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1) :
    (x.q : ℚ)-(frame h y).low ≤ c*w x ∧ (frame h y).high-x.p ≤ c*w x := by
  unfold Limit at bound
  split at bound
  next e =>
    obtain ⟨a,b⟩ := exterior hx rel e pos size
    have d : w x ≤ c*w x := le_mul_of_one_le_left (width_pos hx.1).le bound
    exact ⟨le_trans (sub_le_sub_left a _) d,le_trans (sub_le_sub_right b _) d⟩
  next e =>
    obtain ⟨l,_,u⟩ := frame_bounds (ordered hx rel) pos size
    rw [Directed,if_neg e] at rel
    unfold Zone at hx
    have width : ((z.g+2*(j-z.s) : ℕ) : ℚ) ≤ w x := by
      rw [w,le_sub_iff_add_le]
      exact_mod_cast (by omega : z.g+2*(j-z.s)+x.p ≤ x.q)
    have R := bound.2.trans (mul_le_mul_of_nonneg_left width bound.1)
    constructor
    · refine le_trans (sub_le_sub_left l _) (le_trans ?_ R)
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : x.q ≤ z.k-1-2*z.s+y.p)
    · refine le_trans (sub_le_sub_right u _) (le_trans ?_ R)
      rw [sub_le_iff_le_add]
      exact_mod_cast (by omega : y.q ≤ z.k-1-2*z.s+x.p)

set_option maxHeartbeats 1800000 in
theorem separation {L U p d : ℚ} (ord : L ≤ U) (pos : 0 ≤ d)
    (l : L-p ≤ d) (u : p-U ≤ d) : max (L-p) 0 + max (p-U) 0 ≤ d := by
  rcases le_total p U with e|e
  · rw [max_eq_right (sub_nonpos.mpr e),add_zero]
    exact max_le l pos
  · rw [max_eq_right (sub_nonpos.mpr (ord.trans e)),zero_add]
    exact max_le u pos

set_option maxHeartbeats 1800000 in
def distance (h : Head) (y : SunSpacing.Pair) (δ : ℚ) : ℚ :=
  δ*((frame h y).high-(frame h y).low)

set_option maxHeartbeats 1800000 in
theorem reach {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {δ : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y)
    (push : Push z j (δ*(1-2*h.trim)-h.trim)) :
    (frame h y).low-x.p ≤ distance h y δ ∧ (x.q : ℚ)-(frame h y).high ≤ distance h y δ := by
  obtain ⟨a,b⟩ := shift hx rel push
  dsimp [distance,frame]
  unfold w at *
  constructor
  · linarith only [a]
  · linarith only [b]

set_option maxHeartbeats 1800000 in
theorem range {z : Pattern} {j : ℕ} {x y : SunSpacing.Pair} {h : Head} {δ : ℚ}
    (hx : Zone z j x) (rel : Directed z j x y)
    (pos : 0 ≤ h.trim) (size : 2*h.trim ≤ 1)
    (dd : 0 ≤ δ) (push : Push z j (δ*(1-2*h.trim)-h.trim))
    {i : ℕ} (li : x.p ≤ i) (ui : i ≤ x.q) :
    max ((frame h y).low-i) 0 + max ((i : ℚ)-(frame h y).high) 0 ≤ distance h y δ := by
  have ord := (frame_bounds (ordered hx rel) pos size).2.1
  obtain ⟨a,b⟩ := reach hx rel push
  exact separation ord (mul_nonneg dd (sub_nonneg.mpr ord))
    (le_trans (sub_le_sub_left (by exact_mod_cast li : (x.p : ℚ) ≤ i) _) a)
    (le_trans (sub_le_sub_right (by exact_mod_cast ui : (i : ℚ) ≤ x.q) _) b)

end SunGeo
end

-- SunProfileKernel
section
namespace SunProfile

structure Grid where
  F : Nat
  H : Nat
  width : Nat
  bottom : Nat
  top : Nat
  levels : Nat

def ratio (p : Grid) (j : Nat) : Nat := ((p.levels >>> (24*j)) &&& 16777215)+1

def worst (p : Grid) (a : Nat) : Nat → Nat
  | 0 => ratio p a
  | r+1 => max (worst p a r) (ratio p (a+r+1))

def gap (x y L U R : Nat) : Bool :=
  if y=0 then decide (R*U ≤ (R+1)*x)
  else decide (y ≤ L) || decide (R*y ≤ (R+1)*x)

def len (code : Nat) := (code >>> 2) &&& 65535

def point (code a : Nat) := (code >>> 18) &&& ((1 <<< (a+2))-1)

def lhs (code start : Nat) := (code >>> start) &&& ((1 <<< len code)-1)

def rhs (code start : Nat) := code >>> (start + len code)

def check (p : Grid) (L U : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | 0, a,b,x,y,_ => gap x y L U (worst p a (b-a))
  | n+1, a,b,x,y,code =>
    if code=0 then gap x y L U (worst p a (b-a))
    else if (code &&& 2)=0 then
      let mid := (a+b)/2
      decide (a<b) &&
        check p L U n a mid x y (lhs code 18) &&
        check p L U n (mid+1) b x y (rhs code 18)
    else
      let d := point code a
      let u := d <<< (p.H-a)
      decide (0<d) && p.F%(d <<< (b-a)) == 0 &&
        check p L U n a b x u (lhs code (20+a)) &&
        check p L U n a b u y (rhs code (20+a))

def unit (p : Grid) : Nat := 1 <<< (p.H-p.width)

def tile (p : Grid) (i code : Nat) : Bool :=
  check p (i*unit p) ((i+1)*unit p) 48 p.bottom p.top 0 0 code

end SunProfile
end

-- SunProfileJoin
section
namespace SunProfile

def Tiles (p : Grid) (a b : Nat) : Prop :=
  ∀ i : Nat, a ≤ i → i < b → ∃ code : Nat, tile p i code = true

theorem one {p : Grid} {i code : Nat} (ok : tile p i code = true) :
    Tiles p i (i+1) := by
  intro j hj hl
  have e : j=i := by omega
  subst j
  exact ⟨code,ok⟩

theorem join {p : Grid} {a b c : Nat} (l : Tiles p a b) (r : Tiles p b c) :
    Tiles p a c := by
  intro i lo hi
  by_cases h : i<b
  · exact l i lo h
  · exact r i (by omega) hi

end SunProfile
end

-- SunProfileSound
section
namespace SunProfile

set_option maxHeartbeats 1200000 in
def Denominators (p : Grid) : Prop :=
  ∀ j : ℕ, p.bottom ≤ j → j ≤ p.top → ∀ z : ℚ,
    2^j ≤ z → z ≤ 2^(j+1) →
    ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ (d : ℚ) ≤ z ∧
      (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d

set_option maxHeartbeats 1200000 in
private def Hit (p : Grid) (j : ℕ) (z : ℚ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ ((d * 2^(p.H-j) : ℕ) : ℚ) ≤ z ∧
   (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*((d * 2^(p.H-j) : ℕ) : ℚ)

set_option maxHeartbeats 1200000 in
private def Segment (p : Grid) (L U a b x y : ℕ) : Prop :=
  ∀ j : ℕ, a ≤ j → j ≤ b → ∀ z : ℚ, (L : ℚ) ≤ z → z ≤ U →
    ((ratio p j : ℚ)+1)*x < (ratio p j : ℚ)*z →
    (y=0 ∨ z < y) → Hit p j z

set_option maxHeartbeats 1200000 in
private theorem bounded {p : Grid} {a j n : ℕ} (lo : a ≤ j) (hi : j ≤ a+n) :
    ratio p j ≤ worst p a n := by
  induction n with
  | zero =>
    have eq : j=a := by omega
    rw [eq,worst]
  | succ n ih =>
    rw [worst]
    by_cases q : j ≤ a+n
    · exact le_max_of_le_left (ih q)
    · have eq : j=a+n+1 := by omega
      rw [eq]
      exact le_max_right _ _

set_option maxHeartbeats 1200000 in
private theorem shorten {r R x y : ℕ} (le : r ≤ R) (ok : R*y ≤ (R+1)*x) :
    (r : ℚ)*y ≤ ((r : ℚ)+1)*x := by
  suffices r*y ≤ (r+1)*x by exact_mod_cast this
  have h := Nat.mul_le_mul_right (y-x) le
  rw [Nat.mul_sub,Nat.mul_sub] at h
  rw [Nat.add_mul,Nat.one_mul] at ok ⊢
  omega

set_option maxHeartbeats 1200000 in
private theorem closed {p : Grid} {L U a b x y : ℕ}
    (h : gap x y L U (worst p a (b-a)) = true) :
    Segment p L U a b x y := by
  intro j lo hi z hz hu left right
  have le : ratio p j ≤ worst p a (b-a) := bounded lo (by omega)
  have pos : (0 : ℚ) ≤ ratio p j := Nat.cast_nonneg _
  unfold gap at h
  split at h
  · have g := shorten le (of_decide_eq_true h)
    exact False.elim (left.not_ge ((mul_le_mul_of_nonneg_left hu pos).trans g))
  · rcases right with e | t
    · contradiction
    simp only [Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h | h
    · have e : (y : ℚ) ≤ L := by exact_mod_cast h
      exact False.elim (t.not_ge (e.trans hz))
    · exact False.elim (left.not_ge ((mul_le_mul_of_nonneg_left t.le pos).trans (shorten le h)))

set_option maxHeartbeats 1200000 in
private theorem insert {p : Grid} {L U a b x y d : ℕ}
    (hb : b ≤ p.H) (hd : 0 < d) (dv : p.F%(d <<< (b-a)) = 0)
    (l : Segment p L U a b x (d <<< (p.H-a)))
    (r : Segment p L U a b (d <<< (p.H-a)) y) : Segment p L U a b x y := by
  intro j lo hi z hz hu left right
  by_cases above : (↑(d <<< (p.H-a)) : ℚ) ≤ z
  · by_cases near : (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*↑(d <<< (p.H-a))
    · rw [Nat.shiftLeft_eq] at dv above near
      have div : d * 2^(j-a) ∣ p.F :=
        dvd_trans (Nat.mul_dvd_mul_left d (pow_dvd_pow 2 (by omega : j-a ≤ b-a)))
          (Nat.dvd_of_mod_eq_zero dv)
      refine ⟨d * 2^(j-a),by positivity,div,?_⟩
      rw [Nat.mul_assoc,← pow_add,show j-a+(p.H-j) = p.H-a by omega]
      exact ⟨above,near⟩
    · exact r j lo hi z hz hu (lt_of_not_ge near) right
  · exact l j lo hi z hz hu left (.inr (lt_of_not_ge above))

set_option maxHeartbeats 1200000 in
private theorem sound {p : Grid} {L U n a b x y c : ℕ} (hb : b ≤ p.H)
    (h : check p L U n a b x y c = true) : Segment p L U a b x y := by
  induction n generalizing a b x y c with
  | zero =>
    rw [check] at h
    exact closed h
  | succ n ih =>
    rw [check] at h
    split at h
    · exact closed h
    split at h
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨ab,l⟩,r⟩ := h
      intro j lo hi
      by_cases m : j ≤ (a+b)/2
      · exact ih (by omega) l j lo m
      · exact ih hb r j (by omega) hi
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
      obtain ⟨⟨⟨pos,dv⟩,l⟩,r⟩ := h
      exact insert hb pos dv (ih hb l) (ih hb r)

set_option maxHeartbeats 1200000 in
private theorem span {p : Grid} {a m : ℕ} (hm : 0 < m) (ht : p.top ≤ p.H)
    (tiles : Tiles p a (a+m)) : Segment p (a*unit p) ((a+m)*unit p) p.bottom p.top 0 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨c,h⟩ := tiles (a+m) (by omega) (by omega)
    have t := sound ht (show check p ((a+m)*unit p) ((a+m+1)*unit p) 48 p.bottom p.top 0 0 c = true from by exact h)
    intro j lo hi z hz hu left right
    by_cases e : (↑((a+m)*unit p) : ℚ) ≤ z
    · exact t j lo hi z e hu left right
    · have pos : 0 < m := by
        by_contra he
        have eq : m=0 := by omega
        rw [eq,Nat.add_zero] at e
        contradiction
      have sub : Tiles p a (a+m) := fun i h1 h2 => tiles i h1 (by omega)
      exact ih pos sub j lo hi z hz (le_of_not_ge e) left right

set_option maxHeartbeats 1200000 in
theorem ofTiles {p : Grid} (ht : p.top ≤ p.H) (hw : p.width ≤ p.H)
    (tiles : Tiles p (2^p.width) (2^p.width+2^p.width)) : Denominators p := by
  intro j lo hi z hz hu
  have bot : 2^p.width * unit p = 2^p.H := by
    unfold unit
    rw [Nat.shiftLeft_eq,one_mul,← pow_add,show p.width + (p.H-p.width) = p.H by omega]
  have top : (2^p.width+2^p.width) * unit p = 2^(p.H+1) := by
    rw [Nat.add_mul,bot,pow_succ,Nat.mul_two]
  have step := span (by positivity : 0 < 2^p.width) ht tiles
  rw [bot,top] at step
  have l := mul_le_mul_of_nonneg_right hz (by positivity : (0 : ℚ) ≤ 2^(p.H-j))
  have h := mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℚ) ≤ 2^(p.H-j))
  rw [← pow_add,show j+(p.H-j) = p.H by omega] at l
  rw [← pow_add (2 : ℚ) (j+1) (p.H-j),show j+1+(p.H-j) = p.H+1 by omega] at h
  have pos : 0 < z := lt_of_lt_of_le (by positivity) hz
  have rpos : (0 : ℚ) < ratio p j := by unfold ratio; positivity
  obtain ⟨d,hd,dv,a,b⟩ := step j lo hi (z*2^(p.H-j)) (by exact_mod_cast l)
    (by exact_mod_cast h) (by rw [Nat.cast_zero,mul_zero]; positivity) (.inl rfl)
  push_cast at a b
  rw [← mul_assoc,← mul_assoc] at b
  exact ⟨d,hd,dv,le_of_mul_le_mul_right a (by positivity),le_of_mul_le_mul_right b (by positivity)⟩

end SunProfile
end

-- SunRebase
section
namespace SunProfile

set_option maxHeartbeats 1200000 in
def Certified (qs : List Grid) : Prop := ∀ q ∈ qs, Denominators q

set_option maxHeartbeats 1200000 in
theorem cons {q : Grid} {qs : List Grid} (h : Denominators q) (rest : Certified qs) :
    Certified (q::qs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|m
  · exact h
  · exact rest g m

set_option maxHeartbeats 1200000 in
theorem nil : Certified [] := by simp [Certified]

set_option maxHeartbeats 1200000 in
structure Lift where
  idx : ℕ
  scale : ℕ
  low : ℕ
  high : ℕ

set_option maxHeartbeats 1200000 in
def Lift.test (x : Lift) (p q : Grid) (j : ℕ) : Bool :=
  decide (0 < x.scale ∧ x.scale*q.F ∣ p.F ∧ q.bottom ≤ x.low ∧
    x.low ≤ x.high ∧ x.high ≤ x.low+1 ∧ x.high ≤ q.top ∧
    x.scale*2^x.low ≤ 2^j ∧ 2^(j+1) ≤ x.scale*2^(x.high+1) ∧
    ratio p j ≤ ratio q x.low ∧ ratio p j ≤ ratio q x.high)

set_option maxHeartbeats 1200000 in
def verify (p : Grid) (qs : List Grid) : ℕ → List Lift → Bool
  | j, [] => decide (p.top < j)
  | j, x::xs =>
    match qs[x.idx]? with
    | none => false
    | some q => x.test p q j && verify p qs (j+1) xs

set_option maxHeartbeats 1200000 in
private theorem weaken {z : ℚ} {d x y : ℕ} (lo : (d : ℚ) ≤ z)
    (h : (y : ℚ)*z ≤ (y+1 : ℚ)*d) (small : x ≤ y) :
    (x : ℚ)*z ≤ (x+1 : ℚ)*d := by
  have q : (x : ℚ) ≤ y := by exact_mod_cast small
  have e := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr lo)
  linarith only [e,h]

set_option maxHeartbeats 1200000 in
private theorem lift_round {x : Lift} {p q : Grid} {j : ℕ} {z : ℚ}
    (net : Denominators q) (ok : x.test p q j = true)
    (zl : 2^j ≤ z) (zh : z ≤ 2^(j+1)) :
    ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ (d : ℚ) ≤ z ∧
      (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d := by
  unfold Lift.test at ok
  obtain ⟨pos,dv,lo,ord,near,hi,low,high,r,s⟩ := of_decide_eq_true ok
  have hp : (0 : ℚ) < x.scale := by exact_mod_cast pos
  have l : (2 : ℚ)^x.low ≤ z/x.scale := by
    rw [le_div_iff₀ hp,mul_comm]
    exact le_trans (by exact_mod_cast low) zl
  have h : z/x.scale ≤ (2 : ℚ)^(x.high+1) := by
    rw [div_le_iff₀ hp,mul_comm]
    exact zh.trans (by exact_mod_cast high)
  obtain ⟨i,il,iu,a,b,y⟩ : ∃ i, q.bottom ≤ i ∧ i ≤ q.top ∧ 2^i ≤ z/x.scale ∧
      z/x.scale ≤ 2^(i+1) ∧ ratio p j ≤ ratio q i := by
    by_cases e : x.low=x.high
    · exact ⟨x.low,lo,ord.trans hi,l,by rw [e];exact h,r⟩
    have step : x.high=x.low+1 := by omega
    rcases le_total (z/x.scale) (2^x.high) with m | m
    · exact ⟨x.low,lo,ord.trans hi,l,by rw [← step];exact m,r⟩
    · exact ⟨x.high,lo.trans ord,hi,m,h,s⟩
  obtain ⟨d,dp,div,under,rel⟩ := net i il iu _ a b
  have relative := weaken under rel y
  rw [← mul_div_assoc,div_le_iff₀ hp] at relative
  rw [le_div_iff₀ hp,mul_comm] at under
  refine ⟨x.scale*d,Nat.mul_pos pos dp,(Nat.mul_dvd_mul_left x.scale div).trans dv,?_,?_⟩
  · rw [Nat.cast_mul]
    exact under
  · rw [Nat.cast_mul,mul_comm (x.scale : ℚ),← mul_assoc]
    exact relative

set_option maxHeartbeats 1200000 in
private theorem from_range {p : Grid} {qs : List Grid} {i j : ℕ} {xs : List Lift}
    (cert : Certified qs) (verified : verify p qs i xs = true)
    (lo : i ≤ j) (hi : j ≤ p.top) :
    ∃ q x, Denominators q ∧ Lift.test x p q j = true := by
  induction xs generalizing i with
  | nil =>
    rw [verify] at verified
    have := of_decide_eq_true verified
    omega
  | cons x xs ih =>
    rw [verify] at verified
    split at verified
    · contradiction
    next q h =>
      obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp verified
      by_cases e : i=j
      · subst i
        exact ⟨q,x,cert q (List.mem_of_getElem? h),ok⟩
      · exact ih tail (by omega)

set_option maxHeartbeats 1200000 in
theorem rebase {p : Grid} {qs : List Grid} {xs : List Lift}
    (cert : Certified qs) (verified : verify p qs p.bottom xs = true) :
    Denominators p := by
  intro j lo hi z zl zh
  obtain ⟨q,x,net,check⟩ := from_range cert verified lo hi
  exact lift_round net check zl zh

end SunProfile
end

-- SunProfileNet
section
namespace SunProfile
open SunAffine

set_option maxHeartbeats 1300000 in
def checks (p : Grid) (a b h : ℚ) (j : ℕ) : ℕ → Bool
  | 0 =>
    let v := min (2^(j+1)) h
    decide (v ≤ ((ratio p j : ℚ)+1)*(a*v+b))
  | n+1 =>
    let u := j+n+1
    let v := min (2^(u+1)) h
    decide (v ≤ ((ratio p u : ℚ)+1)*(a*v+b)) && checks p a b h j n

set_option maxHeartbeats 1300000 in
def test (p : Grid) (a b l h : ℚ) (i j : ℕ) : Bool :=
  decide (p.bottom ≤ i ∧ i ≤ j ∧ j ≤ p.top ∧ 2^i ≤ l ∧ h ≤ 2^(j+1)) &&
  checks p a b h i (j-i)

set_option maxHeartbeats 1300000 in
def Good (p : Grid) (a b l h : ℚ) : Prop :=
  ∃ i j, test p a b l h i j = true

set_option maxHeartbeats 1300000 in
private theorem exists_index {p : Grid} {a b h z : ℚ} {i n : ℕ}
    (lo : 2^i ≤ z) (hi : z ≤ 2^(i+n+1)) (target : z ≤ h)
    (ok : checks p a b h i n = true) :
    ∃ j : ℕ, i ≤ j ∧ j ≤ i+n ∧ 2^j ≤ z ∧ z ≤ 2^(j+1) ∧
      ∃ v : ℚ, z ≤ v ∧ v ≤ ((ratio p j : ℚ)+1)*(a*v+b) := by
  induction n with
  | zero =>
    rw [checks] at ok
    exact ⟨i,le_rfl,le_rfl,lo,hi,_,le_min hi target,of_decide_eq_true ok⟩
  | succ n ih =>
    rw [checks] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases le_total z (2^(i+n+1)) with low | high
    · obtain ⟨j,jl,ju,h1,h2,v⟩ := ih low rest
      exact ⟨j,jl,by omega,h1,h2,v⟩
    · exact ⟨i+n+1,by omega,le_rfl,high,hi,_,le_min hi target,of_decide_eq_true first⟩

set_option maxHeartbeats 1300000 in
private theorem last {a b v z : ℚ} {X : ℕ} (hb : 0 ≤ b)
    (hz : 0 ≤ z) (h : z ≤ v) (endpt : v ≤ (X+1 : ℚ)*(a*v+b)) :
    z ≤ (X+1 : ℚ)*(a*z+b) := by
  by_cases slope : 0 ≤ 1-(X+1 : ℚ)*a
  · have e := mul_le_mul_of_nonneg_left h slope
    linarith only [endpt,e]
  · have e := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge slope) hz
    have pos := mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℚ) X) zero_le_one) hb
    linarith only [e,pos]

set_option maxHeartbeats 1300000 in
theorem round {p : Grid} {a b l h z : ℚ} (proved : Denominators p)
    (ok : Good p a b l h) (hb : 0 ≤ b) (lo : l ≤ z) (hi : z ≤ h) :
    ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ (d : ℚ) ≤ z ∧ z-d ≤ a*z+b := by
  obtain ⟨i,j,c⟩ := ok
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨il,ij,ju,low,high⟩,cs⟩ := c
  have eq : i+(j-i)=j := by omega
  obtain ⟨r,rl,ru,zl,zu,v,vz,ve⟩ :=
    exists_index (low.trans lo) (by rw [eq]; exact hi.trans high) hi cs
  obtain ⟨d,dp,dv,dz,qd⟩ := proved r (il.trans rl) (ru.trans (le_of_eq eq |>.trans ju)) z zl zu
  have pos : 0 < (ratio p r + 1 : ℚ) := by positivity
  have dx : (ratio p r + 1 : ℚ)*(z-d) ≤ z := by linarith only [qd]
  exact ⟨d,dp,dv,dz,le_of_mul_le_mul_left
    (dx.trans (last hb ((Nat.cast_nonneg d).trans dz) vz ve)) pos⟩

set_option maxHeartbeats 1300000 in
theorem net {p : Grid} {m : Step} {s : Site} (proved : Denominators p)
    (ok : Good p m.a m.b s.lo s.hi) (hb : 0 ≤ m.b) (dv : p.F ∣ s.F) :
    Net m s := by
  intro z hz
  obtain ⟨d,pd,div,lo,hi⟩ := round proved ok hb hz.1 hz.2
  exact ⟨d,pd,div.trans dv,lo,hi⟩

end SunProfile
end

-- SunFields
section
namespace SunProfile
open SunAffine

set_option maxHeartbeats 1000000 in
def modulus (k i : ℕ) : ℕ :=
  Nat.lcm (SunExact.G k) (i.factorial * (k-1-i).factorial)

set_option maxHeartbeats 1000000 in
def change (p : Grid) (F : ℕ) : Grid := { p with F := F }

set_option maxHeartbeats 1000000 in
def Field (k : ℕ) (p : Grid) : Prop :=
  ∀ i, i < k → Denominators (change p (modulus k i))

set_option maxHeartbeats 1000000 in
def dominates (p q : Grid) (i : ℕ) : ℕ → Bool
  | 0 => decide (ratio p i ≤ ratio q i)
  | n+1 => decide (ratio p (i+n+1) ≤ ratio q (i+n+1)) && dominates p q i n

set_option maxHeartbeats 1000000 in
def conforms (p q : Grid) : Bool :=
  decide (q.bottom ≤ p.bottom ∧ p.top ≤ q.top) && dominates p q p.bottom (p.top-p.bottom)

set_option maxHeartbeats 1000000 in
def supported (k : ℕ) (p : Grid) (qs : List Grid) : Bool :=
  qs.all (conforms p) && (List.range k).all fun i =>
    qs.any fun q => decide (q.F ∣ modulus k i)

set_option maxHeartbeats 1000000 in
private theorem good_ratio {p q : Grid} {i j n : ℕ} (h : dominates p q i n = true)
    (lo : i ≤ j) (hi : j ≤ i+n) : ratio p j ≤ ratio q j := by
  induction n with
  | zero =>
    have e : j=i := by omega
    rw [e]
    rw [dominates] at h
    exact of_decide_eq_true h
  | succ n ih =>
    rw [dominates] at h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : j = i+n+1
    · rw [e]
      exact of_decide_eq_true a
    · exact ih b (by omega)

set_option maxHeartbeats 1000000 in
theorem extend {q : Grid} {F : ℕ} (net : Denominators q) (dv : q.F ∣ F) :
    Denominators (change q F) := by
  intro j lo hi z l u
  obtain ⟨d,p,m,h,g⟩ := net j lo hi z l u
  exact ⟨d,p,m.trans dv,h,g⟩

set_option maxHeartbeats 1000000 in
theorem common {k : ℕ} {q : Grid} (net : Denominators q) (dv : q.F ∣ SunExact.G k) :
    Field k q := fun _ _ => extend net (dv.trans (Nat.dvd_lcm_left _ _))

set_option maxHeartbeats 1000000 in
theorem shared {k : ℕ} {p : Grid} {qs : List Grid} (cert : Certified qs)
    (ok : supported k p qs = true) : Field k p := by
  simp only [supported,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  intro i h j lo hi z l u
  obtain ⟨q,hq,dv⟩ := ok.2 i (List.mem_range.mpr h)
  have cover := ok.1 q hq
  simp only [conforms,Bool.and_eq_true,decide_eq_true_eq] at cover
  change p.bottom ≤ j at lo
  change j ≤ p.top at hi
  obtain ⟨d,pos,div,le,bound⟩ := cert q hq j (cover.1.1.trans lo) (hi.trans cover.1.2) z l u
  have rel : (ratio p j : ℚ) ≤ ratio q j := by
    exact_mod_cast good_ratio cover.2 lo (by omega)
  have gap := mul_le_mul_of_nonneg_right rel (sub_nonneg.mpr le)
  refine ⟨d,pos,div.trans dv,le,?_⟩
  change (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d
  linarith only [gap,bound]

set_option maxHeartbeats 1000000 in
private theorem checks_change (p : Grid) (F i n : ℕ) (a b h : ℚ) :
    checks (change p F) a b h i n = checks p a b h i n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [checks,checks,ih]
    rfl

set_option maxHeartbeats 1000000 in
private theorem good_change {p : Grid} {a b l h : ℚ} (F : ℕ) (ok : Good p a b l h) :
    Good (change p F) a b l h := by
  obtain ⟨i,j,e⟩ := ok
  refine ⟨i,j,?_⟩
  unfold test at *
  rw [checks_change]
  exact e

set_option maxHeartbeats 1000000 in
theorem supply {k : ℕ} {p : Grid} {m : Step} {s : Site} (field : Field k p)
    (i : s.i < k) (F : s.F=modulus k s.i)
    (ok : Good p m.a m.b s.lo s.hi) (hb : 0 ≤ m.b) : Net m s :=
  net (field s.i i) (good_change _ ok) hb (by rw [F]; exact dvd_refl _)

set_option maxHeartbeats 1000000 in
theorem fits {k : ℕ} {s : Site} (h : s.F = modulus k s.i) : SunMiddle.Fits k s := by
  intro i e
  rw [h,← e]
  exact dvd_refl _

end SunProfile
end

-- SunOne
section
namespace SunGeo
open SunSpacing SunAffine SunRouting

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
structure Row where
  h : Head
  δ : ℚ
  E : ℚ
  a : ℚ
  b : ℚ
  t : ℚ
  c : ℚ
  lo : ℚ
  hi : ℚ
  first : ℕ
  last : ℕ

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def site (k i : ℕ) (r : Row) : Site :=
  ⟨i,SunProfile.modulus k i,r.lo,r.hi⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def make (k : ℕ) (x y : SunSpacing.Pair) (r : Row) (h : Head) : Move :=
  ⟨⟨site k x.p r,site k x.q r,(frame h y).low,(frame h y).high,r.δ*r.E,r.a,r.b⟩,
    r.E,distance h y r.δ,h.minimum,h.cap⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def Quant (z : Pattern) (j : ℕ) (r : Row) (h : Head) : Prop :=
  0 ≤ r.h.minimum ∧ r.h.minimum ≤ r.h.cap ∧ 0 ≤ r.h.trim ∧ 2*r.h.trim ≤ 1 ∧
  0 ≤ r.δ ∧ 0 ≤ r.E ∧ 0 ≤ r.a ∧ 0 ≤ r.b ∧
  0 ≤ r.t ∧ r.t ≤ 1 ∧ 1 ≤ r.lo ∧
  r.lo ≤ 1+r.t*r.h.minimum-r.c*(r.δ*r.E) ∧
  (if j < z.s then 1+(1-r.t)*r.h.cap ≤ r.hi else 1+(r.h.cap : ℚ) ≤ r.hi) ∧
  0 ≤ h.trim ∧ 2*h.trim ≤ 1 ∧
  h.minimum ≤ r.δ*r.E ∧ r.δ*r.E+r.E < h.cap+1 ∧
  r.a*(r.h.cap+2-r.δ*r.E)+2*r.b ≤ r.E ∧
  Accept z j r.h.trim r.t ∧
  Limit z j r.c ∧
  Push z j (r.δ*(1-2*h.trim)-h.trim)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
instance (z : Pattern) (j : ℕ) (r : Row) (h : Head) : Decidable (Quant z j r h) := by
  unfold Quant Accept Limit Push
  infer_instance

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
def rowTest (z : Pattern) (p : SunProfile.Grid) (j : ℕ) (r : Row) (h : Head) : Bool :=
  decide (Quant z j r h) && SunProfile.test p r.a r.b r.lo r.hi r.first r.last

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem uses {k : ℕ} {x y : SunSpacing.Pair} {r : Row} {h : Head} :
    Uses k x (make k x y r h) :=
  ⟨rfl,rfl,SunProfile.fits rfl,SunProfile.fits rfl⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
theorem row {z : Pattern} {p : SunProfile.Grid} {j : ℕ}
    {x y : SunSpacing.Pair} {r : Row} {h : Head}
    (cert : SunProfile.Field z.k p) (hs : 1 ≤ z.s)
    (hx : Zone z j x) (rel : Directed z j x y) (checked : rowTest z p j r h = true) :
    Legal (incoming z j r.h x) (make z.k x y r h) := by
  rw [rowTest] at checked
  obtain ⟨test,net⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨mass,cap,trim,half,d,e,a,b,t,small,one,low,large,q,u,under,over,err,
    accept,limit,push⟩ := of_decide_eq_true test
  obtain ⟨order,left,right⟩ := shares hs hx trim half t small accept
  obtain ⟨first,ord,_⟩ := frame_bounds (ordered hx rel) q u
  obtain ⟨l,g⟩ := retention hx rel limit q u
  have pos := mul_nonneg d e
  have guard : Guard (incoming z j r.h x) (make z.k x y r h).step r.t r.c := by
    refine ⟨mass,cap,order,width_pos hx.1,t,small,pos,left,right,ord,l,g,one,one,low,low,?_⟩
    split at large
    next outer =>
      obtain ⟨lb,ub⟩ := exterior hx rel outer q u
      exact .inr ⟨lb,ub,large,large⟩
    · exact .inl ⟨large,large⟩
  have dx := range hx rel q u d push (i := x.p) le_rfl hx.1.le
  have dy := range hx rel q u d push (i := x.q) hx.1.le le_rfl
  have bound : distance h y r.δ*r.E =
      ((frame h y).high-(frame h y).low)*(r.δ*r.E) := by
    unfold distance
    ring
  have within : x.p < z.k ∧ x.q < z.k := by unfold Zone at hx; omega
  have lower : (0 : ℚ) ≤ r.lo := le_trans zero_le_one one
  have suitable : SunProfile.Good p r.a r.b r.lo r.hi := ⟨_,_,net⟩
  refine ⟨⟨lower,lower,a,b,mul_nonneg d (sub_nonneg.mpr ord),dx,dy,err,bound.le⟩,
    guard.endpoints le_rfl ord,guard.endpoints ord le_rfl,?_,?_,pos,
    le_trans (Nat.cast_nonneg _) first,under,over⟩
  · exact SunProfile.supply cert within.1 rfl suitable b
  · exact SunProfile.supply cert within.2 rfl suitable b

end SunGeo
end

-- SunRun
section
namespace SunGeo
open SunSpacing SunAffine SunRouting SunTerminal

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def head (z : Pattern) : List Row → Head
  | [] => ⟨cutoff z.k z.D₀,0,0⟩
  | r::_ => r.h

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def sweep (z : Pattern) (p : SunProfile.Grid) : ℕ → List Row → Bool
  | _,[] => true
  | j,r::rs => rowTest z p j r (head z rs) && sweep z p (j+1) rs

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def bounds (z : Pattern) (n : ℕ) : Prop :=
  1 ≤ z.s ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧ z.D₀+2*z.s+2*z.P+2 ≤ z.k ∧
  2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1 ∧ 23 ≤ z.k ∧ z.k ≤ 49 ∧
  (forLength z.k).lo ≤ z.D₀ ∧ z.D₀ ≤ 10 ∧ z.k ≤ (forLength z.k).hi+2*z.s+2 ∧
  z.s < n ∧ n ≤ z.s+z.J

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
instance (z : Pattern) (n : ℕ) : Decidable (bounds z n) := by
  unfold bounds
  infer_instance

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def test (z : Pattern) (p : SunProfile.Grid) (xs : List Row) : Bool :=
  decide (bounds z xs.length) && sweep z p 0 xs

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
def route (z : Pattern) (xs : List Row) : Route :=
  ⟨z,xs.length,fun j x => incoming z j (head z (xs.drop j)) x⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
private theorem locate {z : Pattern} {p : SunProfile.Grid} {a j : ℕ} {xs : List Row}
    (ok : sweep z p a xs = true) (hj : j < xs.length) :
    ∃ r, head z (xs.drop j)=r.h ∧ rowTest z p (a+j) r (head z (xs.drop (j+1))) = true := by
  induction j generalizing a xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons r rs =>
      rw [sweep] at ok
      exact ⟨r,rfl,(Bool.and_eq_true_iff.mp ok).1⟩
  | succ j ih =>
    cases xs with
    | nil => contradiction
    | cons r rs =>
      rw [sweep] at ok
      obtain ⟨v,eq,h⟩ := ih (Bool.and_eq_true_iff.mp ok).2 (by simp at hj;omega)
      rw [show a+1+j=a+(j+1) by omega] at h
      exact ⟨v,eq,h⟩

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6000 in
theorem legal {z : Pattern} {p : SunProfile.Grid} {xs : List Row}
    (cert : SunProfile.Field z.k p) (ok : test z p xs = true) :
    LegalRoute (route z xs) := by
  unfold test at ok
  obtain ⟨b,e⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,g,d,space,nested,lo,hi,start,stop,limit,more,length⟩ := of_decide_eq_true b
  refine ⟨⟨g,d,space,nested⟩,lo,hi,start,stop,limit,?_,length,?_,?_⟩
  · exact s.trans more.le
  · intro j hj x y hx hy link
    change j+1 < xs.length at hj
    obtain ⟨r,hr,w⟩ := locate e (by omega : j < xs.length)
    rw [zero_add] at w
    refine ⟨make z.k x y r (head z (xs.drop (j+1))),uses,?_,?_⟩
    · change Legal (incoming z j (head z (xs.drop j)) x) _
      rw [hr]
      exact row cert s hx (follow hy link) w
    · dsimp [route,incoming]
      rfl
  · intro j hj x hx
    change j+1 = xs.length at hj
    obtain ⟨r,hr,w⟩ := locate e (by omega : j < xs.length)
    rw [zero_add,hj,List.drop_length] at w
    refine ⟨make z.k x x r (head z []),uses,?_,le_rfl,?_⟩
    · change Legal (incoming z j (head z (xs.drop j)) x) _
      rw [hr]
      exact row cert s hx (endStep hx (by omega)) w
    · change (frame (head z []) x).high ≤ (z.k-1 : ℕ)
      simp only [head,frame,zero_mul,sub_zero]
      change Zone z j x at hx
      exact_mod_cast (by unfold Zone at hx;omega : x.q ≤ z.k-1)

end SunGeo
end

-- Sun19Schedule
section
namespace SunAt19
open SunSpacing SunAffine SunRouting SunTerminal SunMiddle SunGeo

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
def head19 (z : Pattern) : List Row → Head
  | [] => ⟨cutoff19 z.k z.D₀,0,0⟩
  | r::_ => r.h

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
def sweep19 (z : Pattern) (p : SunProfile.Grid) : ℕ → List Row → Bool
  | _,[] => true
  | j,r::rs => rowTest z p j r (head19 z rs) && sweep19 z p (j+1) rs

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
def admissible (z : Pattern) (n : ℕ) : Prop :=
  1 ≤ z.s ∧ Strong19 z ∧ SunPack.plan19.lo ≤ z.D₀ ∧ z.D₀ ≤ 4 ∧
  z.s < n ∧ n ≤ z.s+z.J

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
instance (z : Pattern) (n : ℕ) : Decidable (admissible z n) := by
  unfold admissible
  infer_instance

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
def test (z : Pattern) (p : SunProfile.Grid) (xs : List Row) : Bool :=
  decide (admissible z xs.length) && sweep19 z p 0 xs

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
private theorem steps {z : Pattern} {p : SunProfile.Grid} {u D j : ℕ}
    {x : SunSpacing.Pair} {xs : List SunSpacing.Pair} {r : Row} {rs : List Row}
    (cert : SunProfile.Field z.k p) (hs : 1 ≤ z.s)
    (ok : sweep19 z p j (r::rs) = true)
    (seq : Sequence z j (x::xs)) (length : rs.length ≤ xs.length)
    (ends : z.s ≤ j+rs.length) :
    ∃ ms : List Move,
      Valid (z.k-1) (terminal19 z.k u D z.D₀) (incoming z j r.h x) ms ∧
      Free z.k ms ∧ (active ms).Sublist (sites (x::xs)) := by
  induction rs generalizing j x xs r with
  | nil =>
    rw [sweep19] at ok
    have hx := seq.1
    have leg := row cert hs hx (endStep hx (by simpa using ends)) (Bool.and_eq_true_iff.mp ok).1
    let m := make z.k x x r (head19 z [])
    refine ⟨[m],⟨leg,le_rfl,?_⟩,?_,?_⟩
    · change (frame (head19 z []) x).high ≤ (z.k-1 : ℕ)
      simp only [head19,frame,zero_mul,sub_zero]
      exact_mod_cast (by unfold Zone at hx;omega : x.q ≤ z.k-1)
    · intro s h
      rw [List.mem_singleton] at h
      subst s
      exact ⟨SunProfile.fits rfl,SunProfile.fits rfl⟩
    · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
  | cons v vs ih =>
    cases xs with
    | nil => simp at length
    | cons y ys =>
      rw [sweep19] at ok
      obtain ⟨test,passed⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨hx,links,tail⟩ := seq
      obtain ⟨ms,valid,free,sub⟩ := ih passed tail (by simpa using length)
        (by simp only [List.length_cons] at ends;omega)
      have leg := row cert hs hx (follow tail.1 (links y List.mem_cons_self)) test
      let m := make z.k x y r v.h
      have eq : m.dest = incoming z (j+1) v.h y := by
        dsimp [incoming]
        rfl
      refine ⟨m::ms,⟨leg,by rw [eq];exact valid⟩,?_,?_⟩
      · intro s h
        rcases List.mem_cons.mp h with rfl|ht
        · exact ⟨SunProfile.fits rfl,SunProfile.fits rfl⟩
        · exact free _ ht
      · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ sub)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
def starts (S lam twiceQ : ℕ) (h : Head) : Prop :=
  h.cap=S ∧ h.minimum=(lam : ℚ)*S/100 ∧
    h.trim=(twiceQ : ℚ)/200 ∧ twiceQ ≤ 100

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
instance (S lam twiceQ : ℕ) (h : Head) : Decidable (starts S lam twiceQ h) := by
  unfold starts
  infer_instance

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
def region (k S lam twiceQ : ℕ) : Region :=
  let L := (twiceQ : ℚ)*(k-1 : ℕ)/200
  ⟨(lam : ℚ)*S/100,S,L,((k-1 : ℕ) : ℚ)-L⟩

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
private theorem budget {k m S e C Z lam twiceQ : ℕ} (hm : 0 < m)
    (q : twiceQ ≤ 100) (h : Sun19Criterion.A k m S e C Z lam twiceQ) :
    Start (region k S lam twiceQ) (k-1) S C Z m e := by
  have mass : C ≤ S := by have := h.1; omega
  have l : 100*(C : ℚ)+(lam : ℚ)*S ≤ 100*S := by exact_mod_cast h.1
  have q' : (twiceQ : ℚ) ≤ 100 := by exact_mod_cast q
  have p := mul_le_mul_of_nonneg_right q' (Nat.cast_nonneg (α := ℚ) (k-1))
  have bound :
      100*((e*S+m*Z : ℕ) : ℚ)+(m : ℚ)*((100-twiceQ : ℕ) : ℚ)*(k-1 : ℕ)*C ≤
        (m : ℚ)*((100-twiceQ : ℕ) : ℚ)*(k-1 : ℕ)*S := by exact_mod_cast h.2
  rw [Nat.cast_sub q,Nat.cast_ofNat] at bound
  refine ⟨hm,mass,?_,le_rfl,?_,?_,?_,?_,?_⟩
  · dsimp [region]
    linarith only [l]
  · dsimp [region]
    positivity
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [p]
  · dsimp [region]
    linarith only [bound]
  · dsimp [region]
    linarith only [bound]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
theorem lower {k m S P lam twiceQ : ℕ} {z : Pattern} {xs : List Row} {p : SunProfile.Grid}
    (ran : Table) (hk : z.k=k) (hc : P ≤ z.P) (cert : SunProfile.Field k p)
    (ok : test z p xs = true) (start : starts S lam twiceQ (head19 z xs)) :
    Sun19Criterion.Local k m S P lam twiceQ := by
  subst k
  intro e C Z paid hm h nd bd few
  apply realize ran
  unfold test at ok
  obtain ⟨b,tests⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,enough,startD,stopD,more,length⟩ := of_decide_eq_true b
  obtain ⟨ys,u,D,len,seq,lo,hi,room,all⟩ := strong19 enough nd bd (few.trans hc)
  have lim : 17 ≤ SunPack.plan19.hi := by decide +kernel
  have spaceOK : Room z.k u D z.D₀ := ⟨enough.1,room,startD,lo,stopD,hi.trans lim⟩
  cases ys with
  | nil => simp at len;omega
  | cons x ys =>
    cases xs with
    | nil => simp at more
    | cons r rs =>
      simp only [List.length_cons] at len more length
      obtain ⟨ms,valid,free,sub⟩ := steps (u := u) (D := D) cert s tests seq (by omega) (by omega)
      let f := terminal19 z.k u D z.D₀
      let flex := (slots f ms).map (fun t => t.site)
      have parts : flex.Sublist (sites (x::ys) ++ four u D) := by
        rw [show flex=active ms ++ four f.p f.D from slotSites _ _]
        exact sub.append_right _
      have picked := parts.append_left paid
      have fresh : (paid++flex).Nodup := all.1.sublist picked
      have good : ∀ i ∈ paid++flex, i < z.k :=
        fun i hi => Finset.mem_range.mp (all.2 i (picked.subset hi))
      let us := SunFill.vacant z.k (paid++flex)
      have perm : (paid++us++flex).Perm (List.range z.k) := by
        apply List.Perm.trans (List.perm_append_comm.append_right flex)
        rw [List.append_assoc]
        exact SunFill.complete fresh good
      refine ⟨u,D,z.D₀,us,incoming z 0 r.h x,ms,spaceOK,perm,free,?_,valid⟩
      obtain ⟨c,v,t,hq⟩ := show starts S lam twiceQ r.h from start
      have frameEq : incoming z 0 r.h x = region z.k S lam twiceQ := by
        dsimp [incoming,frame,w,region]
        simp only [c,v,t,zero_add,sub_zero]
        ring_nf
      rw [frameEq]
      exact budget hm hq h

end SunAt19
end

-- SunMatrix19
section
namespace SunProfile

def matrix19_0 : Grid := ⟨12703122432000,42,2,0,42,0x100000400000800000a00000d00001100001f00002300002500003500004000004000005900006700007d00007d00008e00008e00008e00008e00008e00009b00008e00007d00007d00007d00006700006700005900004000004000003500002500001f00001700001100000b000008000007000003000001000000⟩

def matrix19_1 : Grid := ⟨35568742809600,42,2,0,42,0x100000400000800000a00000d00001100001f00002300002500003500004000004000005900006700007d00007d00008e00008e00008e00008e00008e00009b00008e00007d00007d00007d00006700006700005900004000004000003500002500001f00001700001100000b000008000007000003000001000000⟩

def fields19 : List Grid := [matrix19_0, matrix19_1]

end SunProfile
end

-- SunSectors19P01
section
namespace SunProfile

set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector19_0_4 : tile matrix19_0 4 0x119aef640000003003950ce130e000000349f120a4000085c02fd9aa6550000003003453b7c47000023727c482900000697acfac0000d34cd2a040000d3c7b3848000001801a31125c800000060068a1cd50c000000c01ed4597a6400011ba335dec8000c2e075150000000c00d13f440b8000001803da8201fb800023741b9e42000185a19c261c000f7d241dbd000134e076e9ecf22ef00000e746b00000018017a9dbe2380020f3cb90000039ce2800001a755500014e00f8a6f2e6000069f117c0253cd532a8000039a3f800001a6d4380014e00a6ccb3000000c00a597acfac000072e904000034c22a00029c014d4c7b380094d342aa003e74ddd9801b7e564100000018017b2ad4000003002964fae0000060052c9076f400003922e0000018014a93145800d5a51dae0067f21371000038f67090000071ece12000071ee0000003002951f9f40019f0091639c40000060052a3b03b001de9038d0026fa466f480c56963b2e0653c66bbd9000038d324000018014b165e9900000e2cbd320000e2dd00000060052a2e9800033e0122c536c00000c00a5455664003bd186e7804df8977680001c3fbc0000003002f40105439aa180000387bd0000018014a86f7900001a224b90074689aa980277c33c800000c00a5854d0000018014a848e920001a1627c0032f0638c000000c00bd4100fdc0000341b9e42001c783f7c00001c15e600000d0638c000a7007c503a8a80003808a40000006005ec019400000d01148000a700534fef010000340b70800d0d08be38094f4369530347d1b43a01a870d52679720000e78d000073c68000600008019200caceaaa0001cde5cc00030000536c8000069c680017b9c6800018000336c800030000538000678042a9d8013ed3ec03f1cd1fc00018000331ece0000c00014c2c00001a6598005ee6400003001e52fe0001a664034b4d58093f2e26000072b208000696640009396d20001cb4e0001800020064cab50000c00014b00019e016ec98a2c00030000525430000693a80017b92a1800060000a4ea001af275000060000801920136a52004c34a600a7f22100000691adc009391080001a48b8010f22100006000080192010ec7fb80001800029060036e3c00000018013a0000a39c40000e3c00003001e51c60001a3dc02ff492010ae97e04d8e34c90000e3310000600008019b17b40000714db000068b38000938b380001c5ba0001800020064a3000197008451880207a328048b891c00003000061fde0000e1bde400018000286790000343ad000bdc3800006880001ec00f5444007b6898014bd14402d5c2a680001c2790000c0001003360fdf0000e1000003001e509a00a9a178037382bcc00038284800060000800028200000c019941a004e703230000700650000680e800093817e0001fff80001a03a00107023000060000a00000030051403193fc0000681f0164d074047da1840d6346e035573b000060000a7000072fc000300005320017e0000c920001a53001ce52000180002005aa5803c69a01e1c6e00018000313000060000a3001770bc0003000050e0017e0000c10000d080067440091d2004879c00030000620000e20001800020052a4014f00004029940003035944a21 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector19_0_5 : tile matrix19_0 5 0xbbc9f9800000300346b7ec7e800000060072cbd67d60000000c00e5004b527c4829000000352285d28000097c0471af450b0000003003456681968000236b602c680001efad57fa00000030034695db8c000000c00d1548149e00008dd0e4ca0000001801a29f560a0000003007b53b7c470000006a450ba500030b56fd8fd000371814ea7b3c8bbc000035c6d68cd00825df9a060000eef27e600001de21800000c00a5ba780000003002c400f9ba780000018014a0116aebd14004eebd1a280263af95a400adf71b5a3340001dbc7100000035c73300000bf005f6dd27800006b8920000538029b6c058d00000ed5280000060052ad11c100006b619300129d9a065a0001d9a6000000c00a500676c7ea0000060052ac2f8600006b2281000cbacf0e200846b9946605f1d6fd8fd0000357a2858000bfaff5000001d728800000d5da10000a7007c6b3080000060052ab054f80006ad57fa00cbd4fab0000003002f552052780000eabb8000007535880000354fab00029c01f1a8174000018014aa842480077aa2d5d0032eab4de8031dd30e800000c00a5527ad80000d4cd1e00197a325a0000006005ed13600000018016344d80000030029543ebc000035192d000a3c0335a03f20000006005ed01f900000d42bc0000a7005353eac14000350e4ca00d0d47c6f0086b53763602d3d60fda018c70b2b6f95a400018000379af80006bdec00093bdec0001def60001800020064af400003008457760001afd004dfba7800003bb00000c0079b78e2000060000ae0500039d7232002f7702800035c490021ee050000c000100324021d5cd008e6b9f013bd770035ddaa500001d9a600001acfd30024d69f80024f6a940003000056800001ad80014b007156580001ad9004d3b20d4000300006c2f86000180002aff500003b000000c007957c00006b1300add6500205adb409d3ae5100003ae06000180002af00033c0149acc200003000055840001ab500157ab630000300006a6b10000ea800003001e6a05d0000ea000003001e551800a9aaa8031f55f008e74c5d000060000d27ad80003a50000003002454910000074a00001800f2a410000d4b801a3d194800018000343bb000074400001800f2a280054e7fd80000e7fd8000600008019a9f60000d41c0111a8e80543538814aeaf504ebef40000ee6800060000ad90000d7600267770000ef400030000400b1005956c0003b2c000300006b0800060000ab5002febc000180002005aac0045eb401a7d280001d2800030000400b554005be800006a20033aa805476800060000d4000180002a0000d60083d0000c00010027402ed40003039a439b1 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector19_0_6 : tile matrix19_0 6 0x314b6b1800000060072b4d0ce2c000025e010aeb8d46c000001b6c5937000034f28efe40000001801bba0065800000060068b494b68000046f28efe4000000d99b8ac00001a601c8df9a060000001801a2bd4a910000003615f3f00000f780582bbc9f980000036296d630001efb4d0ce2c0026bc0c255c6d68cd00001eef0a00000c00a56f4848003bf661e00000018017ada84a000020e00e2b6c593700107edf9200000f661e000006da84a00053803e2d855380001b727a100b5fae351b00007ae5000000300294019dd5a98000018014ad621620077e9e5b00000c00a5d1c700000006005e8020a00a6e897000000c00a569296d00a0da82ea004176a395c012fdaf6ee008dfcfa44000018014ace331c0001e5f9a0000003002f72e6e0000060052e51dfc800003c9b58000018014aca735800d5b33715808878a5b58c0000d8dabb60002ff17ce800006c7560000538029b88364000000c00bdc41b2000018014ac4aa9000f9e067b0000003002f7012f000006c0cf6000538029abf340c0001b0894600686c2be7e01f5b213ba01476d0032c08af846e3ba0000000c009d00005b7e480006dd7c001c3dd00000c00796f60062fb31800007b31800030000400cdd7d200003d800000c00796c4802a6dac00dcdb6c01f7ead4c0001eaa40000c000100335a940001e9930000180003a38e000079f4880006d0d400093d12e000180002d000000da4000a58038ad2600f0da5e021fb52005936b40105f9b54000060000b39000dbcbf340003cc00000c0079c9b580003c9180001800020066b2a001a765900446ccc00fbf17ce80001e3000000180122c7380017763f9c0105e3ab0000c000163000006c800052c01c5c3c6c0003c23d00003617400049e1c10000c0001c2e8000180002c300033c021562700826c570123f012f0000c00015fa00006c080055d82c00e9b2340bff6798246fb80003d48000300005a400036c0048f390000c0001ca80003000059800bbc30000300005800003630048d90018b6800f2f000036800b780003c0003000040099004d4023140003023942c7d = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector19_0_7 : tile matrix19_0 7 0x71c1bc10000000c00e569a19c58000000decf22ef000021700bf7e98a88000000c00d1f2ae5e000000300345d93a6a8000006f6791778001efdeb214000000300345c2b18a000023600f6b6c5937000000dc706f04000616e7f97f80003df0222571b5a33400007fd04c0000300295fde02000effc22e000018014afc636c0077bf440b8032ff28b8000000c00bdf92b8000018014af770880001f9d1000000c00a57a5c38003bdebaa6801977d31510135fc8340000060052f6c560000003002f7aea080000018017aec9d3540020eef010f000597de021e00007de2000000300295db1580000377d7b00091fad4f000006eba8200053bb53800029e0270bc17ac01167cebe80000300295d1f2a000ef74d8b20065f98640000060052f0ac6280000371c1bc1000bfe3e80000003002c400f9e3e80000018014ae467e00117f11d800000dc5390000a701085cae35005e7e05860000006005ef00f800000c00a56f590a0000dc1e3e0029b738ffc02aede55cbc17e308757fbc040001ff800000180122fdc8c00037fd500105ff800006003cbffc035ffc22e000060000bed780000ff000003001e7e5170000c00017d2001b6fd200e3fdb300000fdb30000600008019af780069fd2f60000c0001f2cc40003f300000c007979e002a6f5700a9df1402a1f7f88000180002f0a0036fb62b0000fb800003001e7aa700000dd6a780127d538000300005d40000180292ec400addde20241f43600001f32c00001b9d7d0024fa1b00007d0d80006000080192e700000c0211e4840000300005cb0006df14e40001f078f8000300005c03e00006e1960017be1ea000180002e100000c01496fb80006e38012adc7a0293ba700b0378a8239fe780006f780073f78000600008016afa00f1bf00497dc0003e3800037380039f380003e70000c0001002c40165700000dd402fb7800f1f800037800b7c0003c0003000040099004d40231400030269429d1 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector19_1_4 : tile matrix19_1 4 0x137c61c00000060068a76f88e000046e5a4a59000000d32b8d340001a601c8c5032f88000000c00e5919bd20000003003451ece1200000069339ff00001ef8a065f100000385d7a200000030034506e790800000687354300001ef46c830c0001c980e4a93e241480089bfaf44fc000000300387fb42be0000018019a73054f380000340b2fc8f80189cedf11c000039e5c8000018014a9f117c00d5ceaaa0000003002f6738a0000060052a6f8c3800069d7628014dcd377b0000e611500000018017b308a8000030029531ece001f34cfb3000a6d36a1c003e795e42b0000072b20800003002952c765c01ab92a180000006005ea4ce7fc00083c99cff80001c9d4000000c00a549f5c00067e49b400000692a18000538072294419002cfa52dad00c8f22b2c000038f2c0000018014b1ce2000003002951d87c000ef47e7d000a0d20adf4032b48cde9011dd2e90400e5b8d324000018014a8d64e00077c597a64000038b890000018014a8aacc80001a30dcf004a7135530000387f7800001a236c00014e00a6c33c800000c00a5437bc8003bd0fcd88019744859000f4d1521e0051f853c980001c1fbe00000c00a5421850003bd08be38019781e7e100000703cfc20000704500000030029503230000034142400091c02ed416f1c00fce04cc0000060052ff78080001a0135400146816e10011ba0c71800eee85d7a2057fa36dc902bee17dccf2e40001cf2e40003000053b9000030000401a59ce2800039c680001800020066a76001a74fa0093f36c80000736c8000300005380006780293347f000060000a6ac00db98454000300005320006da66401574e180a8f2e53800072c0000000c009d000052b2080006969c001c396d20001cbcc0001800020064caa60000c00014b00019e016ea5f8060b93eb8000394140001800020066a52001a74a60044722100000691adc009391080001a48b8010f22100006000080192010ea490038b8ff700003000051ee0001a418015749800bae97f03dce33100000d1a6480127198800030000400cd46e004768e300ade2ab320001c5487800060000801c28b38001c745fba012dc59c0000e2dd0000c00010032518000cb804228a20000e24700000c000187bd000038800000c0079444002a689800a9d1880471c36000070a4180007086140000c000141fbe0001a1390005ee13c8000709c800060000801928400000c021142f009ee861015ce0a120000e0a1200018000282280001800028200000c022141a005f7032300007009aa0000c0001401940001a0460005ee00ca0001800027ff80001a046002bf023000060000a00000030051403713fc0000681f01b4d0740561a1c011a347803d573b000060000a7000072fc000300005320017e0000c920001a53001ce52000180002005aa5803c69a01e1c6e00018000313000060000a3001770bc0003000050d8017e0000c10000d080067440091d2004879c00030000620000e20001800020052a4014f00004029940003035944795 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector19_1_5 : tile matrix19_1 5 0x2f0dcef400000060072dc043f6000001af0dcef400034ed70b70000000c00d1af450b00000035892768000069ad80b1a0000afc05359f426db0000001801cb53c0ea00000073e84db6000006a261d940000d352d09f70000d38069293e24148000035643fb6a002c9df2d40000003002f57a952200000ef7b00000060052af3d0c00006bf340c01adde21800000c00a5ba9f0000018014abaf4500077dc60a00000c00a55c7330003bd7328cc01975e6041012fed80b1a00001db84200000c00a5b533b00001ad70b70014f67e98000000c00bdb34c0000018014ab274d80001d7a285800003afb60000018014ab07ed000d5ac6988004a6b4470402c9ade3880125f5cd680000300296b054f80006ad352c0053d588e00000c00a5a9e07500000752df0000030029553eac001aba74d8a80003a7580000018014aa7940000cf8048aa7c7900147aa10920066eab4de8038dd30e800000c00a5527ad80000e89876500001d159000000c00a551cae3006ad4975400253a15e0000018014aa1c9940077cff1280000d4138b800a750faf000b8d4cd1e00817573ed004adc2695bdec000035f2d40049def60000ef7b0000c0001003240195bc8680003000057a0006dafd00457b9f0000d760003daeec00f7b8c140003b919000060000ae050000600008034b6da0001adf0007bb54a00003b34c0000359fa60049ad3f00049ed52800060000ad0000035b00029600e2acb00003b20d4000300006c1fb4000180002aff500003b000000c007958980476b2800e3d6c8046dae680cc7ae0600003ae060001800020066d6610000180002ad40036d5e0017dd588e0001d5770000c000100336a6b10000ea800003001e555400a9d3fac0001d4000006003caa1c01535460039eac2016ee98ba0000c0001a48800003a4880001800020066a94001a752e004474652000060000d0faf000030000542bc00006a26c0017ba200000c00795140059f3fec000074000001800f29f60000d41c00e7a8e8066b538814b6af8051fef40000edf0000d76000e7760000ef400030000400b1005956c0003b2c000300006b0800060000ab5002febc000180002005aac0045eb401a7d280001d2800030000400b554005be800006a20033aa805476800060000d4000180002a0000d60083d0000c00010027402ed40003036a43669 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector19_1_6 : tile matrix19_1 6 0x1b9adfd0000007a8b1248000006d8827700000d3009d6f0dcef40000006c52dac600000738039b9186e60000006cc7b3780000d3bf340c0000003003457a95220000006c2dbd180001ef6296d6300016180a72ac87f6d4000036784c74c00435edf920000003002f5b9adfd00041f6fc9000006dd7c0000538029ada84a00001b7ac8500807b318000003002975b080000060052b5eddc001ded8553800cbb6818400657a8b12480000f54b70000060052e9e5b00000da82ea000a7d12e0000018014ad1f2e00077e78b400000c00a567dd10003bda00658019769296d00f4dac4ba0076fcc7b3780000797e680000366a4400029c014dca73580001b2f6898014f8ed6000003002958fb5c800ef6427740065d92abc0023fc4aa900001b17ce80014f85b7a300000f0cf00000060052e0e6400000c00a561128c003beff71800006c073f80053b1135500916c648f0033fb37a5201b4e0f6ceef0a000180002dd00000dbd800abed4250000300005b31800006daf80017bd98c0001b6c90010fb5f00006000080192010eeb9400001b5fca0024f6000003001e5b1200f3b6d806d36e400e9fab5300007aa9000030000400cdd38100003d3260001800020066b52001a76a500447a25c00007a25c000300005a400067802939e60001b410007b6930062ed6801f4f36a80000c0001cb9b80003cc00000c007965400006ccc0073f26d60000c0001c84ee800060000b1dac0000f2000003001e71923c0001e3000000180122c5acc0003c600000c007963880596c8d015fd9440369e1e360001e2000006003ce11e80001e1740000c00010033586000d3b1380373c04bc0003000057e80001b020015760b003a6c57018ed9c80891ee0000f520000c0001ce4000300005a000bb690048db00243ca8000300005900003c30000300005800003620048d8c018b6600c4f000036800b780003c0003000040099004d4023140003025342d15 = true := by decide +kernel
set_option maxHeartbeats 120000000 in
set_option maxRecDepth 16000 in
theorem sector19_1_7 : tile matrix19_1 7 0x3516249000000060072b982a79c000025ef392c5e000010b805fbf5e89f8000007e55cbc00000060068bce4b17800046deac15200003dfcf4ce20000007b9adfd0000006e158c500000d373054f38000d3bb274d50000d2c07ad6784c74c00001fee7000000c00a57f4130003bfe51700000018017afaf44fc0020ff608000003f92b800001be51700014e00f8bddc2200006fbab580253bf18db00a9fe7258bc0000fd02c000006f4bd8000538029be41a00000300295e55cbc00efef100000003002c400f9ef100000018014a0116f6c5600000c00a576f890003bddfa6f0040b787545012cdebaa68093feb53c0000006005ef5a9e00000c00a574d8b20000fa23c0000060052f2b8d40000dcde32000a7747ca8008ef8d900000060052b8afa800007c3d4000003002977c48380006e058600053b8a02700476e467e0023bbb0c4f0152e0e54fee70000180002ff00036fed780000df95000127f800001800f3f28b800060000be2800037d2002aefd200edfdb300000fdb30000600008019bea00001bd5c007bf20d0000300005e2a0001bcc0015779e003a6f780139fbfc40000c0001ed8ac0003ee00000c0079777002a6ef10073faa700000dd6a780127d538000300005d40000180293d01000006e91600093e8080001f40400018000200648032ae700000dd3801bfbb1006afe467e000060000b8fa00000c000171e80006e58008ff88ec0000f87a8000600008019bbfe4000060000b7dc0003708002aee3800dddcb60355bc28116ff3c00037bc0039fbc0003f50000c0001002c40165780000df802fbe3800037380039f380003e70000c0001002c40165700000dd402fb7700d8f800037800b7c0003c0003000040099004d4023140003027c42705 = true := by decide +kernel

end SunProfile
end

-- SunFields19
section
namespace SunProfile

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem den_matrix19_0 : Denominators matrix19_0 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector19_0_4) (one sector19_0_5)) (join (one sector19_0_6) (one sector19_0_7)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem den_matrix19_1 : Denominators matrix19_1 :=
  ofTiles (by decide +kernel) (by decide +kernel) (join (join (one sector19_1_4) (one sector19_1_5)) (join (one sector19_1_6) (one sector19_1_7)))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem cert19 : Certified fields19 := (cons den_matrix19_0 (cons den_matrix19_1 nil))

end SunProfile
end

-- SunSupport19
section
namespace SunProfile

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
def p19 : Grid := ⟨2540624486400,42,0,0,42,0x100000400000800000a00000d00001100001f00002300002500003500004000004000005900006700007d00007d00008e00008e00008e00008e00008e00009b00008e00007d00007d00007d00006700006700005900004000004000003500002500001f00001700001100000b000008000007000003000001000000⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem field19 : Field 19 p19 :=
  shared cert19 (by decide +kernel)

end SunProfile
end

-- SunConditional19
section
namespace SunCases

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_1 : SunSpacing.Pattern := ⟨19,7,2,1,2,3⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_1 : List SunGeo.Row := [
  ⟨⟨1610612736,1207959552,41/100⟩,236/153,123211874457/5167,1/66,0,19/550,1,7030124622073/1420925,427617681683/275,22,30⟩,
  ⟨⟨60627864,14308175904/389,4/25⟩,7501/498,4836305957338564466988/12674777241294019,159807079663/23044305897072,709235437502464/1440269118567,4/25,1,16987999261375507143324129/123262208671584334775,1273185169/25,17,25⟩,
  ⟨⟨6128861,45972586361/7999,1/500⟩,1/498,366613781375685690/8507322437563,117144667/17082741552,569019891712/1067671347,1/500,14,349917147605118709931743/34025036089033218500,6128862,13,22⟩,
  ⟨⟨43180,43180/499,1/500⟩,0,18919093618/40412295,331631/40412295,2299301888/40412295,1/500,14/3,14634/12475,43181,0,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_1 : SunAt19.test z19_1 SunProfile.p19 r19_1 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_1 (h : SunAt19.Table) : Sun19Criterion.Local 19 1 1610612736 7 75 82 :=
  SunAt19.lower (z := z19_1) (xs := r19_1) h rfl (by decide +kernel)
    SunProfile.field19 check19_1 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_2 : SunSpacing.Pattern := ⟨19,6,2,2,2,3⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_2 : List SunGeo.Row := [
  ⟨⟨3221225472,9663676416/5,19/50⟩,17/14,45097156636/941,1/66,0,7/100,1,9068555123423/117625,74893492249/25,26,31⟩,
  ⟨⟨106119011,1804023187/31,3/20⟩,1751/248,26317515224/33247,1/127,0,3/20,1,64730174414647/20613140,1804023207/20,21,26⟩,
  ⟨⟨6380482,11172223982/1999,1/250⟩,1/248,1190962737243952736/26561062175549,734823869/107098094160,3554286338048/6693630885,1/250,7,139979935915273266579934/6636945411115306375,6380483,14,22⟩,
  ⟨⟨45019,45019/249,1/250⟩,0,147396707/303831,17593/2126817,119861248/2126817,1/250,7/2,107269/62250,45020,0,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_2 : SunAt19.test z19_2 SunProfile.p19 r19_2 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_2 (h : SunAt19.Table) : Sun19Criterion.Local 19 2 3221225472 6 60 76 :=
  SunAt19.lower (z := z19_2) (xs := r19_2) h rfl (by decide +kernel)
    SunProfile.field19 check19_2 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_3 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_3 : List SunGeo.Row := [
  ⟨⟨4831838208,14495514624/5,37/100⟩,421/308,1488206168680/20749,1/66,0,83/650,1,9176267185035979/33717125,1369826132293/325,28,31⟩,
  ⟨⟨169762882,71470173322/729,11/50⟩,121/8,452701024/379,1/127,0,11/50,1,24191131240684/6907275,3310376224/25,21,26⟩,
  ⟨⟨19260696,776848072/43,1/250⟩,1/48,2208142110250935840/16449640105063,2370611047/342651447792,10729286828032/21415715487,1/250,14,2927801229746955000393/88416815564713625,19260697,15,24⟩,
  ⟨⟨137033,137033/49,1/50⟩,1/248,152065486467464/118227835669,3032749/476712915,32929087488/158904305,1/50,14/3,28440681761752481/868974592167150,137034,5,17⟩,
  ⟨⟨1291,1291/249,1/250⟩,0,21509/585,61/2925,14336/2925,1/250,14/5,63541/62250,1292,0,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_3 : SunAt19.test z19_3 SunProfile.p19 r19_3 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_3 (h : SunAt19.Table) : Sun19Criterion.Local 19 3 4831838208 5 60 74 :=
  SunAt19.lower (z := z19_3) (xs := r19_3) h rfl (by decide +kernel)
    SunProfile.field19 check19_3 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_4 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_4 : List SunGeo.Row := [
  ⟨⟨6442450944,19327352832/5,37/100⟩,421/308,1984274891368/17361,1/55,0,83/650,1,9517558434207983/28211625,1826434842949/325,28,32⟩,
  ⟨⟨270522823,113890108483/729,11/50⟩,121/8,721394200/379,1/127,0,11/50,1,77098744906427/13814550,10550390147/50,22,27⟩,
  ⟨⟨30692563,3713800123/129,1/250⟩,1/48,1414417976095449936/6621564792395,955614539/137929357872,4274369232896/8620584867,1/250,14,322486074236164264081/6101298987278250,30692564,15,24⟩,
  ⟨⟨218057,31151/7,1/50⟩,1/248,472014220199816/252208514389,7286509/1016940435,52399046656/338980145,1/50,14/3,14508373820065367/264818940108450,218058,5,17⟩,
  ⟨⟨1879,1879/249,1/250⟩,0,143413/2925,61/2925,14336/2925,1/250,14/5,64129/62250,1880,0,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_4 : SunAt19.test z19_4 SunProfile.p19 r19_4 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_4 (h : SunAt19.Table) : Sun19Criterion.Local 19 4 6442450944 5 60 74 :=
  SunAt19.lower (z := z19_4) (xs := r19_4) h rfl (by decide +kernel)
    SunProfile.field19 check19_4 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_5 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_5 : List SunGeo.Row := [
  ⟨⟨8053063680,4831838208,37/100⟩,421/308,2480343614056/17361,1/55,0,83/650,1,2379389607209827/5642325,456608710721/65,28,32⟩,
  ⟨⟨338153529,47454211903/243,11/50⟩,121/8,2705228248/1137,1/127,0,11/50,1,32124476161907/4604850,13187987681/50,22,27⟩,
  ⟨⟨38365704,1547416728/43,1/250⟩,1/48,8866663670106472224/33222900983671,4796947063/692043834096,21371846164480/43252739631,1/250,14,1686381773716147613767/25510441826747375,38365705,16,25⟩,
  ⟨⟨272444,272444/49,1/50⟩,1/248,36403044318448/15913602311,20283653/2759131515,26187268096/183942101,1/50,14/3,4044442746724151/58482488492925,272445,6,18⟩,
  ⟨⟨2296,2296/249,1/250⟩,0,23678/429,23/2145,32768/2145,1/250,14/5,32273/31125,2297,0,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_5 : SunAt19.test z19_5 SunProfile.p19 r19_5 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_5 (h : SunAt19.Table) : Sun19Criterion.Local 19 5 8053063680 5 60 74 :=
  SunAt19.lower (z := z19_5) (xs := r19_5) h rfl (by decide +kernel)
    SunProfile.field19 check19_5 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_6 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_6 : List SunGeo.Row := [
  ⟨⟨9663676416,28991029248/5,37/100⟩,421/308,2976412336744/17361,1/55,0,83/650,1,14276337637890287/28211625,2739652264261/325,28,32⟩,
  ⟨⟨405784235,170835162935/729,11/50⟩,121/8,3246273896/961,1/105,0,11/50,1,3241490867537/7005690,3165117043/10,18,28⟩,
  ⟨⟨54470516,6590932436/129,1/250⟩,1/48,5978757245468885280/15787378927961,2280752729/328856211984,10114376105984/20553513249,1/250,14,23908185829249893410123/254571485213371125,54470517,16,25⟩,
  ⟨⟨386594,386594/49,1/50⟩,1/248,3370320317109664/1061800067123,32269403/4281321765,37159305216/285421451,1/50,14/3,386561896041544418/3902115246677025,386595,6,18⟩,
  ⟨⟨3186,1062/83,1/250⟩,0,27772/429,23/2145,32768/2145,1/250,14/5,10906/10375,3187,0,11⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_6 : SunAt19.test z19_6 SunProfile.p19 r19_6 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_6 (h : SunAt19.Table) : Sun19Criterion.Local 19 6 9663676416 5 60 74 :=
  SunAt19.lower (z := z19_6) (xs := r19_6) h rfl (by decide +kernel)
    SunProfile.field19 check19_6 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_7 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_7 : List SunGeo.Row := [
  ⟨⟨11274289152,33822867456/5,37/100⟩,421/308,3472481059432/12433,1/39,0,83/650,1,9738544962561967/20203625,3196260974917/325,28,33⟩,
  ⟨⟨661059824,278306185904/729,11/50⟩,121/8,5288478608/961,1/105,0,11/50,1,13201708318967/17514225,12890666593/25,19,28⟩,
  ⟨⟨88737479,10737234959/129,1/250⟩,1/48,608485584/871,1/127,0,1/250,14,3628592214539/28089750,88737480,16,26⟩,
  ⟨⟨713160,101880/7,1/50⟩,1/248,4252425424/746783,713/93345,11534336/93345,1/50,14/3,449534665417/2430778665,713161,7,19⟩,
  ⟨⟨5717,5717/249,1/250⟩,0,200836345/2013726,25903/2013726,4391424/335621,1/250,14/5,67967/62250,5718,0,12⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_7 : SunAt19.test z19_7 SunProfile.p19 r19_7 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_7 (h : SunAt19.Table) : Sun19Criterion.Local 19 7 11274289152 5 60 74 :=
  SunAt19.lower (z := z19_7) (xs := r19_7) h rfl (by decide +kernel)
    SunProfile.field19 check19_7 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_8 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_8 : List SunGeo.Row := [
  ⟨⟨12884901888,38654705664/5,37/100⟩,39/22,283467841580/897,1/39,0,83/650,1,15957951022413/37375,3652869685573/325,28,33⟩,
  ⟨⟨876230786,34173000654/61,27/100⟩,121/8,7009846304/849,1/91,0,27/100,1,68300877273871/2589450,31982423739/50,24,29⟩,
  ⟨⟨133137540,5369880780/43,1/250⟩,1/48,6390602016/6097,1/127,0,1/250,14,181471836963/936325,133137541,17,26⟩,
  ⟨⟨1069991,1069991/49,1/50⟩,1/248,19015500936/2267767,55/9144,1114112/1143,1/50,14/3,1555390822547/5556029150,1069992,8,20⟩,
  ⟨⟨8418,2806/83,1/250⟩,0,418948/3003,41/3003,12288/1001,1/250,14/5,11778/10375,8419,0,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_8 : SunAt19.test z19_8 SunProfile.p19 r19_8 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_8 (h : SunAt19.Table) : Sun19Criterion.Local 19 8 12884901888 5 60 74 :=
  SunAt19.lower (z := z19_8) (xs := r19_8) h rfl (by decide +kernel)
    SunProfile.field19 check19_8 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_9 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_9 : List SunGeo.Row := [
  ⟨⟨14495514624,43486543872/5,37/100⟩,39/22,318901321772/897,1/39,0,83/650,1,17952694895949/37375,4109478396229/325,28,33⟩,
  ⟨⟨985759634,630239766,27/100⟩,121/8,7886077088/849,1/91,0,27/100,1,1259647322659/42450,35980226691/50,24,29⟩,
  ⟨⟨149779732,18123347572/129,1/250⟩,1/48,553032864/469,1/127,0,1/250,14,235564268537/1080375,149779733,17,27⟩,
  ⟨⟨1203740,1203740/49,1/50⟩,1/248,20839837296/2267767,55/9144,1114112/1143,1/50,14/3,177459656153/555602915,1203741,8,20⟩,
  ⟨⟨9226,9226/249,1/250⟩,0,150692/1001,41/3003,12288/1001,1/250,14/5,35738/31125,9227,0,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_9 : SunAt19.test z19_9 SunProfile.p19 r19_9 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_9 (h : SunAt19.Table) : Sun19Criterion.Local 19 9 14495514624 5 60 74 :=
  SunAt19.lower (z := z19_9) (xs := r19_9) h rfl (by decide +kernel)
    SunProfile.field19 check19_9 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_10 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_10 : List SunGeo.Row := [
  ⟨⟨17716740096,53150220288/5,37/100⟩,39/22,389768282156/897,1/39,0,83/650,1,21942182643021/37375,5022695817541/325,29,33⟩,
  ⟨⟨1204817331,46987875909/61,27/100⟩,121/8,9638538664/849,1/91,0,27/100,1,187827411153607/5178900,87951665263/100,25,29⟩,
  ⟨⟨183064117,22150758157/129,1/250⟩,1/48,1255296816/871,1/127,0,1/250,14,7485702768997/28089750,183064118,18,27⟩,
  ⟨⟨1471238,1471238/49,1/50⟩,1/248,24488510016/2267767,55/9144,1114112/1143,1/50,14/3,1106504019748/2778014575,1471239,8,20⟩,
  ⟨⟨10842,3614/83,1/250⟩,0,518332/3003,41/3003,12288/1001,1/250,14/5,12182/10375,10843,0,13⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_10 : SunAt19.test z19_10 SunProfile.p19 r19_10 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_10 (h : SunAt19.Table) : Sun19Criterion.Local 19 11 17716740096 5 60 74 :=
  SunAt19.lower (z := z19_10) (xs := r19_10) h rfl (by decide +kernel)
    SunProfile.field19 check19_10 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_11 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_11 : List SunGeo.Row := [
  ⟨⟨24159191040,14495514624,37/100⟩,2281/1188,28701118957896/46237,1/37,0,83/650,1,9904695767116727/15027025,1369826132033/65,29,34⟩,
  ⟨⟨1812579400,4134493611400/3469,71/250⟩,121/8,14500635216/649,1/66,0,71/250,1,556788781857/1023355,6489034257/5,19,30⟩,
  ⟨⟨360281576,43594070696/129,1/250⟩,3/244,87908705032/25623,1/105,0,1/250,14,34945016799131/45907875,360281577,19,28⟩,
  ⟨⟨3473033,10419099/247,3/250⟩,1/498,110520661594269654/4475974278025,60929641/8987777808,322445737984/561736113,3/250,14/3,3049227891176235907/11055656466721750,3473034,8,21⟩,
  ⟨⟨24741,24741/499,1/500⟩,0,47017/154,41/6006,204800/3003,1/500,14/5,274241/249500,24742,0,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_11 : SunAt19.test z19_11 SunProfile.p19 r19_11 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_11 (h : SunAt19.Table) : Sun19Criterion.Local 19 15 24159191040 5 60 74 :=
  SunAt19.lower (z := z19_11) (xs := r19_11) h rfl (by decide +kernel)
    SunProfile.field19 check19_11 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_12 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_12 : List SunGeo.Row := [
  ⟨⟨25769803776,77309411328/5,37/100⟩,2281/1188,30614526888264/46237,1/37,0,83/650,1,52825044086774419/75135125,7305739370821/325,29,34⟩,
  ⟨⟨1933418026,4410126517306/3469,71/250⟩,121/8,15467344224/649,1/66,0,71/250,1,14847699774792/25583875,173040913452/125,19,30⟩,
  ⟨⟨384300347,46500341987/129,1/250⟩,3/244,93769285156/25623,1/105,0,1/250,14,74549362928239/91815750,384300348,19,28⟩,
  ⟨⟨3704569,11113707/247,3/250⟩,1/498,380790510289116882/14482285798243,197491459/29080498608,1031826472960/1817531163,3/250,14/3,790218856957830986459/2682843444124515750,3704570,8,21⟩,
  ⟨⟨26346,26346/499,1/500⟩,0,6664699148/20969025,48819/6989675,1402925056/20969025,1/500,14/5,137923/124750,26347,0,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_12 : SunAt19.test z19_12 SunProfile.p19 r19_12 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_12 (h : SunAt19.Table) : Sun19Criterion.Local 19 16 25769803776 5 60 74 :=
  SunAt19.lower (z := z19_12) (xs := r19_12) h rfl (by decide +kernel)
    SunProfile.field19 check19_12 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_13 : SunSpacing.Pattern := ⟨19,5,2,1,3,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_13 : List SunGeo.Row := [
  ⟨⟨51539607552,154618822656/5,37/100⟩,2281/1188,61229053774152/41485,1/33,0,83/650,1,15031603863952103/13482625,14611478741317/325,30,35⟩,
  ⟨⟨4309772173,9830590326613/3469,71/250⟩,121/8,34478177400/649,1/66,0,71/250,1,66193822893357/51167750,771449219217/250,20,31⟩,
  ⟨⟨856641926,103653673046/129,1/250⟩,3/244,209020630432/22207,1/91,0,1/250,14,570758171016136/358087875,856641927,20,29⟩,
  ⟨⟨9528101,1504437/13,3/250⟩,1/498,101261474686503410/1518568264567,63031749/9147875024,294871465984/571742189,3/250,14/3,33972951589988554283/44418121738584750,9528102,9,23⟩,
  ⟨⟨66816,66816/499,1/500⟩,0,5562637/8085,47/5390,425984/8085,1/500,14/5,79079/62375,66817,0,16⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_13 : SunAt19.test z19_13 SunProfile.p19 r19_13 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_13 (h : SunAt19.Table) : Sun19Criterion.Local 19 32 51539607552 5 60 74 :=
  SunAt19.lower (z := z19_13) (xs := r19_13) h rfl (by decide +kernel)
    SunProfile.field19 check19_13 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_14 : SunSpacing.Pattern := ⟨19,4,3,2,2,3⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_14 : List SunGeo.Row := [
  ⟨⟨77309411328,57982058496,63/200⟩,277/546,8442187717236/3659,1/33,0,167/1400,1,3679249106565511/640325,11915313021103/175,32,35⟩,
  ⟨⟨3477761438,963339918326/823,9/200⟩,121/158,4010848960/77,1/66,0,9/200,1,7364058867369/576100,332126217429/100,23,31⟩,
  ⟨⟨91979850,3709853950/93,21/200⟩,3001/498,1582699518567635304456/2288664235244837,34541933747/4387558016205,474764612337664/4387558016205,21/200,1,6034133737889914737921/283794365170359788,329287867/4,14,26⟩,
  ⟨⟨4858821,14581321821/3499,1/500⟩,1/498,676786810662029670/19738490276669,270786461/39634978896,1353317974016/2477186181,1/500,6,273582287072887833554749/34532488739032415500,4858822,12,22⟩,
  ⟨⟨34356,34356/499,1/500⟩,0,11718136058/30220575,78189/10073525,1829441536/30220575,1/500,3,70964/62375,34357,0,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_14 : SunAt19.test z19_14 SunProfile.p19 r19_14 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_14 (h : SunAt19.Table) : Sun19Criterion.Local 19 48 77309411328 4 75 63 :=
  SunAt19.lower (z := z19_14) (xs := r19_14) h rfl (by decide +kernel)
    SunProfile.field19 check19_14 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_15 : SunSpacing.Pattern := ⟨19,3,3,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_15 : List SunGeo.Row := [
  ⟨⟨309237645312,154618822656,3/10⟩,569/962,297486614792068/14999,1/15,0,4/25,1,4877605379852701/374975,6493990551577/25,33,37⟩,
  ⟨⟨31564959995,17960462237155/1531,13/100⟩,177/121,3819360159637/4654,1/37,0,13/100,1,23127450551417531/71252740,549230303933/20,28,34⟩,
  ⟨⟨2021134095,357740734815/298,7/25⟩,2167/166,335508260102/13123,1/66,0,7/25,1,4235085573173/1777570,7276082747/5,21,30⟩,
  ⟨⟨359316150,778638097050/2333,1/500⟩,1/123,11048971674/3229,1/105,0,1/500,12,25135986161579/75332570,359316151,18,28⟩,
  ⟨⟨3449613,3449613/124,1/125⟩,1/498,19221842009036766/783604318345,10664809/1573481232,56518475776/98342577,1/125,4,64439355660928797/2429173386869500,3449614,4,21⟩,
  ⟨⟨24579,24579/499,1/500⟩,0,87001/286,41/6006,204800/3003,1/500,12/5,274079/249500,24580,0,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_15 : SunAt19.test z19_15 SunProfile.p19 r19_15 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_15 (h : SunAt19.Table) : Sun19Criterion.Local 19 192 309237645312 3 50 60 :=
  SunAt19.lower (z := z19_15) (xs := r19_15) h rfl (by decide +kernel)
    SunProfile.field19 check19_15 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_16 : SunSpacing.Pattern := ⟨19,6,2,2,2,3⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_16 : List SunGeo.Row := [
  ⟨⟨2415919104,7247757312/5,19/50⟩,17/14,33822867484/941,1/66,0,7/100,1,6801416370911/117625,56170119193/25,25,31⟩,
  ⟨⟨79589258,1353017386/31,3/20⟩,1751/248,19738136480/33247,1/127,0,3/20,1,24273817634483/10306570,676508703/10,21,26⟩,
  ⟨⟨4785362,8379168862/1999,1/250⟩,1/248,72534003550917344/2147368229381,59138181/8658504400,296190574592/541156525,1/250,7,8485540305070965544086/536573636316577375,4785363,13,22⟩,
  ⟨⟨33914,33914/249,1/250⟩,0,325785332/848859,6563/848859,17199104/282953,1/250,7/2,48082/31125,33915,0,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_16 : SunAt19.test z19_16 SunProfile.p19 r19_16 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_16 (h : SunAt19.Table) : Sun19Criterion.Local 19 3 2415919104 6 60 76 :=
  SunAt19.lower (z := z19_16) (xs := r19_16) h rfl (by decide +kernel)
    SunProfile.field19 check19_16 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_17 : SunSpacing.Pattern := ⟨19,6,2,2,2,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_17 : List SunGeo.Row := [
  ⟨⟨4026531840,2415919104,19/50⟩,17/14,56371445788/941,1/66,0,7/100,1,2267138775187/23525,18723373061/5,26,31⟩,
  ⟨⟨132648764,2255028988/31,3/20⟩,1751/248,32896893968/33247,1/127,0,3/20,1,20228178390082/5153285,563757252/5,21,26⟩,
  ⟨⟨7975603,13965280853/1999,1/250⟩,1/248,472349316917751176/8448953705555,234351059/34067416752,1110714515456/2129213547,1/250,7,22266669337669641170383/844472922870222250,7975604,14,22⟩,
  ⟨⟨56131,56131/249,1/250⟩,0,8147509927/13842675,118523/13842675,747229184/13842675,1/250,7/2,118381/62250,56132,0,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_17 : SunAt19.test z19_17 SunProfile.p19 r19_17 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_17 (h : SunAt19.Table) : Sun19Criterion.Local 19 5 4026531840 6 60 76 :=
  SunAt19.lower (z := z19_17) (xs := r19_17) h rfl (by decide +kernel)
    SunProfile.field19 check19_17 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_18 : SunSpacing.Pattern := ⟨19,6,2,2,2,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_18 : List SunGeo.Row := [
  ⟨⟨2147483648,6442450944/5,19/50⟩,17/14,30064771100/941,1/66,0,7/100,1,6045703453407/117625,49928994841/25,25,30⟩,
  ⟨⟨70746007,1202682119/31,3/20⟩,1751/248,17545010232/37463,1/144,0,3/20,1,58364981608771/23227060,1202682139/20,21,25⟩,
  ⟨⟨3774958,6609951458/1999,1/250⟩,1/248,394836395228522624/14743575191825,403922321/59448271248,2102863560704/3715516953,1/250,7,1837843654901398763572/147362034042290875,3774959,13,21⟩,
  ⟨⟨26888,26888/249,1/250⟩,0,6962117854/21595035,152419/21595035,477261824/7198345,1/250,7/2,44569/31125,26889,0,14⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_18 : SunAt19.test z19_18 SunProfile.p19 r19_18 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_18 (h : SunAt19.Table) : Sun19Criterion.Local 19 4 2147483648 6 60 76 :=
  SunAt19.lower (z := z19_18) (xs := r19_18) h rfl (by decide +kernel)
    SunProfile.field19 check19_18 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_19 : SunSpacing.Pattern := ⟨19,6,2,2,2,3⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_19 : List SunGeo.Row := [
  ⟨⟨2684354560,1610612736,19/50⟩,17/14,37580963868/941,1/66,0,7/100,1,1511425857683/23525,12482248709/5,25,31⟩,
  ⟨⟨88432509,1503352653/31,3/20⟩,1751/248,21931262728/33247,1/127,0,3/20,1,53941814984193/20613140,1503352673/20,21,26⟩,
  ⟨⟨5317068,9310186068/1999,1/250⟩,1/248,814382793628332464/21737893744435,599770291/87650378928,2961905188864/5478148683,1/250,7,19090714009704092720433/1086351239878139125,5317069,14,22⟩,
  ⟨⟨37614,12538/83,1/250⟩,0,2835480304/6796713,18027/2265571,400584704/6796713,1/250,7/2,16644/10375,37615,0,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_19 : SunAt19.test z19_19 SunProfile.p19 r19_19 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_19 (h : SunAt19.Table) : Sun19Criterion.Local 19 5 2684354560 6 60 76 :=
  SunAt19.lower (z := z19_19) (xs := r19_19) h rfl (by decide +kernel)
    SunProfile.field19 check19_19 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_20 : SunSpacing.Pattern := ⟨19,6,2,2,2,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_20 : List SunGeo.Row := [
  ⟨⟨3758096384,11274289152/5,19/50⟩,17/14,52613349404/941,1/66,0,7/100,1,10579980958431/117625,87375740953/25,26,31⟩,
  ⟨⟨123805513,2104693721/31,3/20⟩,1751/248,30703767720/33247,1/127,0,3/20,1,75518533845101/20613140,2104693741/20,21,26⟩,
  ⟨⟨7443896,13034261896/1999,1/250⟩,1/248,546259047398279280/10461410202221,289959149/42181936464,1382222495744/2636371029,1/250,7,64328271022683168191633/2614044874279972375,7443897,14,22⟩,
  ⟨⟨52427,52427/249,1/250⟩,0,1415168729/2554629,108337/12773145,232640512/4257715,1/250,7/2,114677/62250,52428,0,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_20 : SunAt19.test z19_20 SunProfile.p19 r19_20 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_20 (h : SunAt19.Table) : Sun19Criterion.Local 19 7 3758096384 6 60 76 :=
  SunAt19.lower (z := z19_20) (xs := r19_20) h rfl (by decide +kernel)
    SunProfile.field19 check19_20 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_21 : SunSpacing.Pattern := ⟨19,6,2,2,2,4⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_21 : List SunGeo.Row := [
  ⟨⟨4294967296,12884901888/5,19/50⟩,17/14,60129542172/941,1/66,0,7/100,1,12091406793439/117625,99857989657/25,26,31⟩,
  ⟨⟨141492015,2405364255/31,3/20⟩,1751/248,35090020216/33247,1/127,0,3/20,1,17261378655111/4122628,481072855/4,21,26⟩,
  ⟨⟨8507310,14896299810/1999,1/250⟩,1/248,2157826008480987776/36207399037777,1004931025/145993524624,4739048636416/9124595289,1/250,7,50893640301369835517412/1809464766912905575,8507311,14,23⟩,
  ⟨⟨59836,59836/249,1/250⟩,0,37179815938/59649975,514847/59649975,3186200576/59649975,1/250,7/2,61043/31125,59837,0,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_21 : SunAt19.test z19_21 SunProfile.p19 r19_21 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_21 (h : SunAt19.Table) : Sun19Criterion.Local 19 8 4294967296 6 60 76 :=
  SunAt19.lower (z := z19_21) (xs := r19_21) h rfl (by decide +kernel)
    SunProfile.field19 check19_21 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_22 : SunSpacing.Pattern := ⟨19,5,2,1,3,2⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_22 : List SunGeo.Row := [
  ⟨⟨5368709120,3221225472,37/100⟩,421/308,1653562409576/17361,1/55,0,83/650,1,1586259739929443/5642325,304405807169/65,28,32⟩,
  ⟨⟨225435686,94908423806/729,11/50⟩,121/8,1803485504/1137,1/127,0,11/50,1,32124477974282/6907275,4395995902/25,22,27⟩,
  ⟨⟨25577136,1031611152/43,1/250⟩,1/48,230419902285877920/1293833230559,186635231/26950970736,838111625216/1684435671,1/250,14,306142148110616854109/6954353614254625,25577137,15,24⟩,
  ⟨⟨181801,181801/49,1/50⟩,1/248,307713133122568/192255864709,5383069/775203555,131060334592/775203555,1/50,14/3,63711294428622577/1413080605611150,181802,5,17⟩,
  ⟨⟨1606,1606/249,1/250⟩,0,25352/585,61/2925,14336/2925,1/250,14/5,31928/31125,1607,0,10⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_22 : SunAt19.test z19_22 SunProfile.p19 r19_22 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_22 (h : SunAt19.Table) : Sun19Criterion.Local 19 10 5368709120 5 60 74 :=
  SunAt19.lower (z := z19_22) (xs := r19_22) h rfl (by decide +kernel)
    SunProfile.field19 check19_22 (by decide +kernel)

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def z19_23 : SunSpacing.Pattern := ⟨19,5,2,1,3,3⟩

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private def r19_23 : List SunGeo.Row := [
  ⟨⟨34359738368,103079215104/5,37/100⟩,2281/1188,40819369183560/46237,1/37,0,83/650,1,70433392093125267/75135125,9740985827653/325,29,34⟩,
  ⟨⟨2577890702,5880168691262/3469,71/250⟩,121/8,20623125632/649,1/66,0,71/250,1,19796927690134/25583875,230721217954/125,19,30⟩,
  ⟨⟨512400463,62000456023/129,1/250⟩,3/244,4630581980/949,1/105,0,1/250,14,33133040043577/30605250,512400464,20,28⟩,
  ⟨⟨4939426,14818278/247,3/250⟩,1/498,1401209533824689640/40211094701693,551809757/80744062032,2751537446912/5046503877,3/250,14/3,1468880378602654260068/3724552646744314125,4939427,8,22⟩,
  ⟨⟨34916,34916/499,1/500⟩,0,12124226218/30867375,240727/30867375,619753472/10289125,1/500,14/5,71104/62375,34917,0,15⟩]

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
private theorem check19_23 : SunAt19.test z19_23 SunProfile.p19 r19_23 = true :=
  by decide +kernel

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 16000 in
theorem route19_23 (h : SunAt19.Table) : Sun19Criterion.Local 19 64 34359738368 5 60 74 :=
  SunAt19.lower (z := z19_23) (xs := r19_23) h rfl (by decide +kernel)
    SunProfile.field19 check19_23 (by decide +kernel)

end SunCases
end

-- SunRoute19
section
namespace SunCases

theorem case19_1 (ran : SunAt19.Table) : Sun19Criterion.Local 19 1 1610612736 7 75 82 := route19_1 ran

theorem case19_2 (ran : SunAt19.Table) : Sun19Criterion.Local 19 2 3221225472 6 60 76 := route19_2 ran

theorem case19_3 (ran : SunAt19.Table) : Sun19Criterion.Local 19 3 4831838208 5 60 74 := route19_3 ran

theorem case19_4 (ran : SunAt19.Table) : Sun19Criterion.Local 19 4 6442450944 5 60 74 := route19_4 ran

theorem case19_5 (ran : SunAt19.Table) : Sun19Criterion.Local 19 5 8053063680 5 60 74 := route19_5 ran

theorem case19_6 (ran : SunAt19.Table) : Sun19Criterion.Local 19 6 9663676416 5 60 74 := route19_6 ran

theorem case19_7 (ran : SunAt19.Table) : Sun19Criterion.Local 19 7 11274289152 5 60 74 := route19_7 ran

theorem case19_8 (ran : SunAt19.Table) : Sun19Criterion.Local 19 8 12884901888 5 60 74 := route19_8 ran

theorem case19_9 (ran : SunAt19.Table) : Sun19Criterion.Local 19 9 14495514624 5 60 74 := route19_9 ran

theorem case19_10 (ran : SunAt19.Table) : Sun19Criterion.Local 19 11 17716740096 5 60 74 := route19_10 ran

theorem case19_11 (ran : SunAt19.Table) : Sun19Criterion.Local 19 15 24159191040 5 60 74 := route19_11 ran

theorem case19_12 (ran : SunAt19.Table) : Sun19Criterion.Local 19 16 25769803776 5 60 74 := route19_12 ran

theorem case19_13 (ran : SunAt19.Table) : Sun19Criterion.Local 19 32 51539607552 5 60 74 := route19_13 ran

theorem case19_14 (ran : SunAt19.Table) : Sun19Criterion.Local 19 48 77309411328 4 75 63 := route19_14 ran

theorem case19_15 (ran : SunAt19.Table) : Sun19Criterion.Local 19 192 309237645312 3 50 60 := route19_15 ran

theorem case19_16 (ran : SunAt19.Table) : Sun19Criterion.Local 19 3 2415919104 6 60 76 := route19_16 ran

theorem case19_17 (ran : SunAt19.Table) : Sun19Criterion.Local 19 5 4026531840 6 60 76 := route19_17 ran

theorem case19_18 (ran : SunAt19.Table) : Sun19Criterion.Local 19 4 2147483648 6 60 76 := route19_18 ran

theorem case19_19 (ran : SunAt19.Table) : Sun19Criterion.Local 19 5 2684354560 6 60 76 := route19_19 ran

theorem case19_20 (ran : SunAt19.Table) : Sun19Criterion.Local 19 7 3758096384 6 60 76 := route19_20 ran

theorem case19_21 (ran : SunAt19.Table) : Sun19Criterion.Local 19 8 4294967296 6 60 76 := route19_21 ran

theorem case19_22 (ran : SunAt19.Table) : Sun19Criterion.Local 19 10 5368709120 5 60 74 := route19_22 ran

theorem case19_23 (ran : SunAt19.Table) : Sun19Criterion.Local 19 64 34359738368 5 60 74 := route19_23 ran

end SunCases
end

-- SunJoin19
section
namespace SunAdjust19
open SunCases

set_option maxHeartbeats 1900000 in
theorem jobs19 (ran : SunAt19.Table) : Jobs 19 family19 := by
  unfold Jobs
  simp only [family19, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true]
  exact ⟨(case19_1 ran), (case19_2 ran), (case19_3 ran), (case19_4 ran), (case19_5 ran), (case19_6 ran), (case19_7 ran), (case19_8 ran), (case19_9 ran), (case19_10 ran), (case19_11 ran), (case19_12 ran), (case19_13 ran), (case19_14 ran), (case19_15 ran), (case19_16 ran), (case19_17 ran), (case19_18 ran), (case19_19 ran), (case19_20 ran), (case19_21 ran), (case19_22 ran), (case19_23 ran)⟩

theorem part : Covered 19 family19 5 14 := combine checked19_5 (combine checked19_6 (combine checked19_7 (combine checked19_8 (combine checked19_9 (combine checked19_10 (combine checked19_11 (combine checked19_12 (checked19_13))))))))
end SunAdjust19
end

open SunAdjust SunAdjust19
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2.H3 := by
  dsimp only [OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2.H3]
  intro table n r J t hn hr cp hm pref peak lo hi
  obtain ⟨T,test⟩ := part t.val lo hi
  exact SunAdjust19.cover safe19 (jobs19 table) hn hr cp hm pref peak
    (init_ok (Nat.add_pos_left hr _) safe19.2.2.2.2.2.2.2.1) test
