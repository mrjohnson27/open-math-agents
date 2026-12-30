import OMAReductions.R_mo_161095_R1
import Mathlib

-- Reduction mo-161095.R1.H2.R1 of step mo-161095.R1.H2
-- Credit: @MonMothma1ABY

/-!
Normalize the two maxima as p = g x and a = g y. The resulting
inverse coefficient n obeys 0 < n < g².
Consequently n is the least inverse of x² modulo g(x+y). Below x+y
it is already determined by x,y alone. Above that threshold we prove
8kd < g for k = n/(x+y), d = (y-x)/g.

The signed trace viewpoint also occurs in the notes by @joce and in
the root problem's second reduction. The congruence here follows by
a finite ring argument. The subtable count uses the parent reduction
by @connoranderson.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e09ad5baf4344e5c6315debece403708ab15b764/reductions/mo-161095.R2.lean#L380-L390 (via LTS Wiki)

open OMA.S_mo_161095

namespace OMA.R_mo_161095_R1_H2_R1

theorem fromDivisor {c v : ℕ} (hc : 2 ≤ c) (hv : 0 < v) (hvc : v < c)
    (hd : v ∣ c^2-1) : IsNontrivialHT (c+(c^2-1)/v) (c+v) c := by
  have he : (c^2-1)/v*v + 1 = c^2 := by
    rw [Nat.div_mul_cancel hd, Nat.sub_add_cancel (by nlinarith)]
  refine Hik.factor_param.mpr ⟨hc, (c^2-1)/v, v, hv, ?_, rfl, rfl, he⟩
  apply (Nat.le_div_iff_mul_le hv).mpr
  have hl : v*v + 1 ≤ c^2 := by nlinarith [Nat.pow_le_pow_left (show v+1 ≤ c by omega) 2]
  omega

theorem dualFactors {x y X Y : ℕ} (hxy : x.Coprime y) (he : x * X = y * Y) (hy : 0 < y) :
    ∃ z : ℕ, X = y*z ∧ Y = x*z := by
  obtain ⟨z,hz⟩ := hxy.symm.dvd_of_dvd_mul_left (show y ∣ x * X from ⟨Y, he⟩)
  refine ⟨z, hz, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hy
  rw [← he, hz]
  ring

theorem integralSlope {x y g v w z : ℕ} (hxy : x.Coprime y) (hx : 0 < x)
    (h₁ : x*z = g*y*v+1) (h₂ : y*z = g*x*w+1) :
    ∃ n : ℕ, z+g*v = x*n ∧ z+g*w = y*n ∧
    n*x^2 = g*(x+y)*v+1 ∧ n*y^2 = g*(x+y)*w+1 ∧ z^2 = g^2*v*w+n := by
  have h : x*(z+g*w) = y*(z+g*v) := by nlinarith only [h₁,h₂]
  obtain ⟨n, hn₁, hn₂⟩ := dualFactors hxy.symm h.symm hx
  refine ⟨n, hn₁, hn₂, ?_, ?_, ?_⟩
  · nlinarith only [congrArg (· * x) hn₁, h₁]
  · nlinarith only [congrArg (· * y) hn₂, h₂]
  · apply Nat.eq_of_mul_eq_mul_left hx
    nlinarith only [hn₁, congrArg (· * z) h₁, congrArg (· * (g*v)) h₂]

theorem noSquare {a p v w : ℕ} (hv : 0 < v) (hpa : p < a)
    (he : a^2*v+a = p^2*w+p) (m : ℕ) (hm : m^2 = v*w) : False := by
  have hi : (m*p)^2 + v*p = (v*a)^2 + v*a := by
    nlinarith only [congrArg (· * v) he, congrArg (· * p^2) hm]
  have hlt : v*a < m*p := by
    by_contra! h
    nlinarith only [hi, Nat.pow_le_pow_left h 2, Nat.mul_lt_mul_of_pos_left hpa hv]
  have h' := Nat.pow_le_pow_left (show v*a+1 ≤ m*p by omega) 2
  nlinarith only [hi,h',Nat.zero_le (v*a),Nat.zero_le (v*p)]

theorem slopeBounds {x y g n v w : ℕ}
    (hxy : x < y) (hg : 0 < g) (hw : 2*w < g*x)
    (h₁ : n*x^2 = g*(x+y)*v+1) (h₂ : n*y^2 = g*(x+y)*w+1) :
    0 < n ∧ n < g^2 := by
  constructor
  · by_contra! h
    rw [show n=0 by omega,zero_mul] at h₁
    omega
  · have h1 := Nat.mul_le_mul_left (g*w) (show x+y ≤ 2*y by omega)
    have h2 := Nat.mul_le_mul_left (g*y) (show 2*w+1 ≤ g*x by omega)
    have hy : 0 < y := by omega
    have h3 := Nat.mul_lt_mul_of_pos_left hxy (show 0 < g^2*y by positivity)
    have h4 : 0 < g*y := by positivity
    by_contra! hl
    nlinarith only [h1, h2, h3, h4, h₂, Nat.mul_le_mul_right (y^2) hl]

theorem stepSizes {g x y z v w n : ℕ} (hg : 0 < g) (hxy : x < y)
    (h₁ : x*z = g*y*v+1) (h₂ : y*z = g*x*w+1)
    (hn₁ : z+g*v = x*n) (hn₂ : z+g*w = y*n) :
    ∃ d : ℕ, 0 < d ∧ y = x+g*d ∧ w = v+n*d := by
  have hgz : g.Coprime z := by
    apply Nat.Coprime.of_dvd_right (show z ∣ g*y*v+1 by rw [← h₁]; exact dvd_mul_left _ _)
    rw [mul_assoc]
    simp
  have hd : g ∣ (y-x)*z := by
    rw [Nat.sub_mul,h₂,h₁, Nat.add_sub_add_right, mul_assoc, mul_assoc, ← Nat.mul_sub]
    exact dvd_mul_right _ _
  obtain ⟨d,hd⟩ := hgz.dvd_of_dvd_mul_right hd
  have hy : y=x+g*d := by omega
  refine ⟨d, Nat.pos_of_ne_zero (fun h => by subst d; simp at hy; omega), hy, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left hg
  nlinarith only [hn₁,hn₂,congrArg (· * n) hy]

theorem divisorIdentity {g x y n v w d z : ℕ}
    (hy : y = x+g*d) (hw : w = v+n*d)
    (h₁ : n*x^2 = g*(x+y)*v+1) (hn₁ : z+g*v = x*n) :
    (g*d)^2*n + (x+y)*(2*z) = 4+(x+y)*(g*(v+w)) := by
  subst y w
  nlinarith only [congrArg (· * 4) h₁, congrArg (· * (2*(x+(x+g*d)))) hn₁]

theorem slopeCoprime {g x y v n : ℕ} (h : n*x^2 = g*(x+y)*v+1) :
    g.Coprime n := by
  apply Nat.Coprime.of_dvd_right (show n ∣ g*(x+y)*v+1 by rw [← h]; exact dvd_mul_right _ _)
  rw [mul_assoc]
  simp

theorem gapGcd {d g n : ℕ} (hgn : g.Coprime n) :
    (g^2*d).gcd (n*d) = d := by
  rw [Nat.gcd_mul_right]
  simp [(hgn.pow_left 2).gcd_eq_one]

theorem growth {a p c r v w : ℕ} (hcr : c < r) (hw : w < r) (hw0 : 0 < w)
    (hA : (a+(c+v))*c=a*(c+v)+1) (hP : (p+(r+w))*r=p*(r+w)+1)
    (he : a*(c+v)*c=p*(r+w)*r) :
    9*(r-c)+p+w < a+v := by
  have hT : 4*r ≤ p+(r+w) := by
    by_contra! ht
    have hsq : 2*r*w + 1 ≤ r^2+w^2 := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show w+1 ≤ r by omega)
      rw [hd]
      nlinarith
    nlinarith only [hP, Nat.mul_le_mul_right w (show p+(r+w)+1 ≤ 4*r by omega), hsq,
      hw0]
  have hdiff : c^2*(a+(c+v)) + r = r^2*(p+(r+w)) + c := by
    nlinarith only [congrArg (· * c) hA, congrArg (· * r) hP,he]
  have hT' : 8*c^2+1 < (c+r)*(p+(r+w)) := by
    nlinarith only [Nat.mul_le_mul_left (c+r) hT, Nat.mul_le_mul_left c (show c+1 ≤ r by omega),
      Nat.pow_le_pow_left (show c+1 ≤ r by omega) 2]
  obtain ⟨d,hr⟩ := Nat.exists_eq_add_of_le hcr.le
  have hd : 0 < d := by omega
  rw [hr, Nat.add_sub_cancel_left]
  subst r
  by_contra! hbad
  nlinarith only [hdiff, Nat.mul_le_mul_left (c^2) hbad, Nat.mul_lt_mul_of_pos_left hT' hd]

theorem traceDvd {a c v : ℕ} (h : (a+(c+v))*c=a*(c+v)+1) :
    (24:ℤ) ∣ ((a:ℤ)^2-1)*v := by
  have he : ((a:ℤ)+(c+v))*c=a*((c:ℤ)+v)+1 := by exact_mod_cast h
  have h₀ : ((a:ℤ)-c)*v+1=(c:ℤ)^2 := by linarith
  have small : ∀ u t z : ZMod 8, (u-t)*z+1=t^2 → (u^2-1)*z=0 := by decide +kernel
  have three : ∀ u t z : ZMod 3, (u-t)*z+1=t^2 → (u^2-1)*z=0 := by decide +kernel
  have h8 : (8:ℤ) ∣ ((a:ℤ)^2-1)*v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
    push_cast
    apply small _ (c : ZMod 8) _
    simpa using congrArg (fun i : ℤ => (i : ZMod 8)) h₀
  have h3 : (3:ℤ) ∣ ((a:ℤ)^2-1)*v := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    apply three _ (c : ZMod 3) _
    simpa using congrArg (fun i : ℤ => (i : ZMod 3)) h₀
  omega

theorem traceGap {a p c r v w : ℕ} (hcr : c+4 ≤ r) (hw : w < r) (hw0 : 0 < w)
    (hA : (a+(c+v))*c=a*(c+v)+1) (hP : (p+(r+w))*r=p*(r+w)+1)
    (he : a*(c+v)*c=p*(r+w)*r) (he' : a^2*v+a=p^2*w+p) :
    48 ≤ a+v-(p+w) ∧ 24 ∣ a+v-(p+w) := by
  have hl := growth (by omega : c < r) hw hw0 hA hP he
  have hd := dvd_sub (traceDvd hP) (traceDvd hA)
  have h' : (a:ℤ)^2*v+a=(p:ℤ)^2*w+p := by exact_mod_cast he'
  have hi : ((p:ℤ)^2-1)*w-((a:ℤ)^2-1)*v = a+v-((p:ℤ)+w) := by linarith
  rw [hi] at hd
  omega

theorem canonical {n x S v : ℕ} (hn : n < S) (h : n*x^2 = S*v+1) :
    (((x^2:ℕ) : ZMod S)⁻¹).val = n := by
  have : NeZero S := ⟨by omega⟩
  have e : (n:ZMod S)*((x^2:ℕ):ZMod S) = 1 := by
    simpa only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,Nat.cast_one]
      using congrArg (fun t : ℕ => (t : ZMod S)) h
  have hu : IsUnit ((x^2:ℕ):ZMod S) := by
    exact ⟨⟨_, _, (mul_comm _ _).trans e, e⟩, rfl⟩
  have hv : ((x^2:ℕ):ZMod S)⁻¹ = (n:ZMod S) := by
    calc
      _ = ((n:ZMod S)*((x^2:ℕ):ZMod S))*((x^2:ℕ):ZMod S)⁻¹ := by rw [e,one_mul]
      _ = _ := by rw [mul_assoc,ZMod.mul_inv_of_unit _ hu,mul_one]
  rw [hv, ZMod.val_natCast_of_lt hn]

theorem liftBound {g x y d n w : ℕ}
    (hg : 0 < g) (hx : 0 < x) (hxy : x < y) (hy : y = x+g*d)
    (hw : 2*w < g*x) (hny : n*y^2 = g*(x+y)*w+1)
    (k : ℕ) (hk : k*(x+y) ≤ n) :
    2*k*y^2 < g^2*x ∧ 8*k*d < g := by
  have hky : k*y^2 ≤ g*w := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left (x+y) (show g*w+1 ≤ k*y^2 by omega)
    nlinarith only [Nat.mul_le_mul_right (y^2) hk, hny,h1,hx,hxy]
  have hb : 2*k*y^2 < g^2*x := by nlinarith only [hky,Nat.mul_lt_mul_of_pos_left hw hg]
  have hsq : 4*x*g*d ≤ y^2 := by
    rw [hy]
    zify
    nlinarith only [sq_nonneg ((x:ℤ)-g*d)]
  refine ⟨hb, ?_⟩
  by_contra! he
  nlinarith only [hb, Nat.mul_le_mul_left (g*x) he, Nat.mul_le_mul_left (2*k) hsq]

theorem recover {n x y g v w z : ℕ}
    (hx : 0 < x) (hg : 0 < g) (h₁ : n*x^2 = g*(x+y)*v+1)
    (h₂ : n*y^2 = g*(x+y)*w+1) (hn₁ : z+g*v = x*n) :
    (n*x^2-1)/(g*(x+y)) = v ∧ (n*y^2-1)/(g*(x+y)) = w ∧ x*n-g*v=z := by
  have hs : 0 < g*(x+y) := by positivity
  rw [h₁,h₂,Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hs,
    Nat.mul_div_cancel_left _ hs]
  exact ⟨rfl,rfl,by omega⟩

theorem gapDivisor {g x y n v w d z : ℕ}
    (hy : y = x+g*d) (hw : w = v+n*d)
    (h₁ : n*x^2 = g*(x+y)*v+1) (hn₁ : z+g*v = x*n)
    (hlim : 4 < (g*d)^2*n) (hx : 0 < x) :
    (x+y) ∣ (g*d)^2*n-4 := by
  have h := divisorIdentity hy hw h₁ hn₁
  have ht : 2*z ≤ g*(v+w) := by
    by_contra! hf
    have := Nat.mul_lt_mul_of_pos_left hf (show 0 < x+y by omega)
    omega
  refine ⟨g*(v+w)-2*z, ?_⟩
  rw [Nat.mul_sub]
  omega

theorem minSize {g n d : ℕ} (hd : 0 < d) (hn : 0 < n) (h : 48 ≤ (g^2-n)*d) :
    7 ≤ g*d ∧ 4 < (g*d)^2*n := by
  have h1 := Nat.mul_le_mul_right d (Nat.sub_le (g^2) n)
  have h2 := Nat.mul_le_mul_left (g^2*d) hd
  have h3 : 48 ≤ (g*d)^2 := by nlinarith only [h,h1,h2]
  have h4 := Nat.mul_le_mul_left ((g*d)^2) hn
  constructor
  · by_contra! hbad
    nlinarith only [h3,Nat.pow_le_pow_left (show g*d ≤ 6 by omega) 2]
  · nlinarith only [h3,h4]

open Finset

theorem maxCoordinates {a b c p q r : ℕ} (hp : 0 < p) (hpa : p < a)
    (he : a*b*c=p*q*r) :
    ∃ g x y z : ℕ, 0 < g ∧ 0 < x ∧ x < y ∧ x.Coprime y ∧ p=g*x ∧ a=g*y ∧
      b*c=x*z ∧ q*r=y*z := by
  let g := p.gcd a
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  let x := p/g
  let y := a/g
  have hx : p=g*x := (Nat.mul_div_cancel' (Nat.gcd_dvd_left p a)).symm
  have hy : a=g*y := (Nat.mul_div_cancel' (Nat.gcd_dvd_right p a)).symm
  have hxy : x.Coprime y := Nat.coprime_div_gcd_div_gcd hg
  have hx0 : 0 < x := Nat.pos_of_ne_zero (fun hz => by
    rw [hz,mul_zero] at hx
    exact hp.ne' hx)
  have hlt : x < y := by
    by_contra! h
    have := Nat.mul_le_mul_left g h
    omega
  have hl : y*(b*c) = x*(q*r) := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc g y, ← mul_assoc g x, ← hy, ← hx]
    simpa only [mul_assoc] using he
  obtain ⟨z,hz,hz'⟩ := dualFactors hxy.symm hl hx0
  exact ⟨g,x,y,z,hg,hx0,hlt,hxy,hx,hy,hz,hz'⟩

/-- The 2 by 2 subtable away from the maxima contributes at least three
different primes to the common cofactor. -/
theorem corePrimes {a b c p q r x y z : ℕ} (h : IsNontrivialHT a b c)
    (k : IsNontrivialHT p q r) (hxy : x.Coprime y) (hz : 0 < z)
    (ho : b*c=x*z) (hp : q*r=y*z)
    (hd : 8 ≤ (univ.filter (fun i : Fin 3 × Fin 3 =>
      1 < (![a,b,c] i.1).gcd (![p,q,r] i.2))).card) :
    3 ≤ z.primeFactors.card := by
  let C (i : Fin 3 × Fin 3) := (![a,b,c] i.1).gcd (![p,q,r] i.2)
  let S := univ.filter (fun i => 1 < C i)
  let B := univ.filter (fun i : Fin 3 × Fin 3 => i.1 ≠ 0 ∧ i.2 ≠ 0)
  have hb : B.card = 4 := by decide
  have hb' : (S ∪ B).card ≤ 9 :=
    (card_le_univ _).trans (by decide)
  change 8 ≤ S.card at hd
  have hm := card_union_add_card_inter S B
  have hl : 3 ≤ (S ∩ B).card := by omega
  refine hl.trans (card_le_card_of_injOn (fun i => (C i).minFac) ?_ ?_)
  · intro i hi
    obtain ⟨hs,ht⟩ := mem_inter.mp hi
    have hci : 1 < C i := (mem_filter.mp hs).2
    obtain ⟨hi₁,hi₂⟩ := (mem_filter.mp ht).2
    have mem {u v w : ℕ} {j : Fin 3} (hj : j ≠ 0) : ![u,v,w] j ∣ v*w := by
      fin_cases j
      · exact (hj rfl).elim
      · exact dvd_mul_right _ _
      · exact dvd_mul_left _ _
    have h1 : C i ∣ b*c := (Nat.gcd_dvd_left _ _).trans (mem hi₁)
    have h2 : C i ∣ q*r := (Nat.gcd_dvd_right _ _).trans (mem hi₂)
    have h3 := Nat.dvd_gcd h1 h2
    rw [ho,hp,Nat.gcd_mul_right,hxy.gcd_eq_one,one_mul] at h3
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), (Nat.minFac_dvd _).trans h3, hz.ne'⟩
  · intro i hi j _ hij
    have hc : 1 < C i := (mem_filter.mp (mem_inter.mp hi).1).2
    by_contra hn
    have cop : (C i).Coprime (C j) := Hik.cell_coprime h k hn
    have hdj := Nat.minFac_dvd (C j)
    change (C i).minFac = (C j).minFac at hij
    rw [← hij] at hdj
    exact (Nat.minFac_prime (by omega : C i ≠ 1)).ne_one
      (Nat.eq_one_of_dvd_coprimes cop (Nat.minFac_dvd _) hdj)

-- Related full-row result: https://github.com/lefttosolve2/open-math-agents/blob/6ad7d09a4e58bc8c565dcc90a21b1e60d6750214/reductions/mo-161095.R2.lean#L88-L122 (via LTS Wiki)
/-- Two complementary factors of y satisfy different square bounds. -/
theorem splitMaximum {a b c p q r g x y : ℕ}
    (h : IsNontrivialHT a b c) (k : IsNontrivialHT p q r)
    (he : a*b*c=p*q*r) (hpa : p<a) (ha : a=g*y) (hp : p=g*x)
    (hx : 0<x) (hgap : x+g ≤ y) (hy : y ∣ q*r) :
    ∃ i j : ℕ, i*j=y ∧ i.Coprime j ∧ 1 < i ∧ 1 < j ∧
      i^2 < g*y ∧ j^2 < g*(x+y) := by
  let i := y.gcd q
  let j := y.gcd r
  have hqr := (Hik.pairwise_entries k).2.2
  have hprod : i*j=y := by
    dsimp [i,j]
    rw [← hqr.gcd_mul, Nat.gcd_eq_left hy]
  have hiq : i ∣ q := Nat.gcd_dvd_right _ _
  have hjr : j ∣ r := Nat.gcd_dvd_right _ _
  have hya : y ∣ a := by rw [ha]; exact dvd_mul_left _ _
  have hia : i ∣ a := (Nat.gcd_dvd_left _ _).trans hya
  have hja : j ∣ a := (Nat.gcd_dvd_left _ _).trans hya
  obtain ⟨hr,hrq,hqp⟩ := Hik.bounds k
  have hq : q < a := by omega
  have hfirst := (Hik.signed_squares h).1
  obtain ⟨_,hsecond,hthird⟩ := Hik.signed_squares k
  rw [← he] at hsecond hthird
  have lower {t u : ℕ} {v : ℤ} (htu : t ∣ u) (hd : (u:ℤ)^2 ∣ v) : (t:ℤ)^2 ∣ v :=
    (pow_dvd_pow_of_dvd (show (t:ℤ) ∣ u by exact_mod_cast htu) 2).trans hd
  have hdi : i^2 ∣ a-q := by
    have hsub := dvd_sub (lower hiq hsecond) (lower hia hfirst)
    have hd : (i:ℤ)^2 ∣ ((a-q:ℕ):ℤ) := by
      rw [Nat.cast_sub hq.le]
      rw [show ((a:ℤ)-q) = ((a*b*c:ℕ):ℤ)-q-(((a*b*c:ℕ):ℤ)-a) by ring]
      exact hsub
    exact_mod_cast hd
  have hdj : j^2 ∣ a+r := by
    have hsub := dvd_sub (lower hjr hthird) (lower hja hfirst)
    have hd : (j:ℤ)^2 ∣ ((a+r:ℕ):ℤ) := by
      rw [Nat.cast_add]
      rw [show ((a:ℤ)+r) = ((a*b*c:ℕ):ℤ)+r-(((a*b*c:ℕ):ℤ)-a) by ring]
      exact hsub
    exact_mod_cast hd
  have hi : i^2 < g*y := by
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hq) hdi
    omega
  have hj : j^2 < g*(x+y) := by
    have := Nat.le_of_dvd (show 0<a+r by omega) hdj
    rw [Nat.mul_add]
    omega
  have hlt : g*(x+y) < y^2 := by
    have h₁ := Nat.mul_le_mul_right y hgap
    have h₂ := Nat.mul_lt_mul_of_pos_right (show g < y by omega) hx
    nlinarith only [h₁,h₂]
  have hiy : i < y := by
    by_contra! hf
    nlinarith only [hi,hlt,Nat.pow_le_pow_left hf 2,Nat.zero_le (g*x)]
  have hjy : j < y := by
    by_contra! hf
    exact (not_lt_of_ge (Nat.pow_le_pow_left hf 2)) (hj.trans hlt)
  refine ⟨i,j,hprod,(hqr.of_dvd_left hiq).of_dvd_right hjr, ?_, ?_, hi,hj⟩
  · by_contra! hm
    nlinarith only [Nat.mul_le_mul_right j hm,hprod,hjy]
  · by_contra! hm
    nlinarith only [Nat.mul_le_mul_left i hm,hprod,hiy]

theorem mixedNoSquare {p c u w : ℕ} (hw : 0<w) (hc : 0<c) (hpc : c<p)
    (he : p^2*w+p+c = c^2*u) (m : ℕ) (hm : m^2=w*u) : False := by
  have hi : (m*c)^2=(w*p)^2+w*(p+c) := by
    nlinarith only [congrArg (· * w) he, congrArg (· * c^2) hm]
  have hlt : w*p < m*c := by
    by_contra! h
    have hpos : 0 < w*(p+c) := by positivity
    nlinarith only [hi, Nat.pow_le_pow_left h 2, hpos]
  have h' := Nat.pow_le_pow_left (show w*p+1 ≤ m*c by omega) 2
  nlinarith only [hi,h',Nat.mul_lt_mul_of_pos_left hpc hw]

theorem extraSquares {a p c r v w : ℕ}
    (h : IsNontrivialHT a (c+v) c) (k : IsNontrivialHT p (r+w) r)
    (he : a*(c+v)*c=p*(r+w)*r)
    (hcr : c+4 ≤ r) (hv : v<w) :
    (∀ m : ℕ, m^2 ≠ w*(a-c)) ∧ (∀ m : ℕ, m^2 ≠ w*(a+(c+v))) := by
  have ht := h.1.2.2
  have hp := k.1.2.2
  have hl := k.1.2.1
  obtain ⟨hc,hc',hca⟩ := Hik.bounds h
  have hw : 0 < w := by omega
  have hep : p*(r+w)*r=p^2*w+p := by nlinarith only [congrArg (· * p) hp]
  have hab : a*(c+v)*c=(c+v)^2*(a-c)+(c+v) := by
    obtain ⟨t,ha⟩ := Nat.exists_eq_add_of_le (show c ≤ a by omega)
    rw [ha,Nat.add_sub_cancel_left]
    rw [ha] at ht
    nlinarith only [congrArg (· * (c+v)) ht]
  have hb : a*(c+v)*c+c=c^2*(a+(c+v)) := by nlinarith only [congrArg (· * c) ht]
  refine ⟨noSquare hw (by omega : c+v<p) ?_,mixedNoSquare hw (by omega : 0<c) (by omega : c<p) ?_⟩
  · rw [← hep,← he,hab]
  · rw [← hep,← he,hb]

theorem collisionData {a p c r v w : ℕ}
    (hcr : c+4 ≤ r) (hv : 0 < v)
    (hvw : v < w) (hw : w < r) (hpa : p < a)
    (h : IsNontrivialHT a (c+v) c) (k : IsNontrivialHT p (r+w) r)
    (he : a*(c+v)*c=p*(r+w)*r)
    (hd : 8 ≤ (univ.filter (fun i : Fin 3 × Fin 3 =>
      1 < (![a,c+v,c] i.1).gcd (![p,r+w,r] i.2))).card) :
    ∃ g x y z n d : ℕ,
    0 < g ∧ 0 < x ∧ x < y ∧ x.Coprime y ∧ 0 < d ∧ y = x+g*d ∧
    0 < n ∧ n < g^2 ∧ g.Coprime n ∧ 7 ≤ g*d ∧ 4 < (g*d)^2*n ∧
    x+y ∣ (g*d)^2*n-4 ∧ 48 ≤ (g^2-n)*d ∧ 24 ∣ (g^2-n)*d ∧
    n*x^2 = g*(x+y)*v+1 ∧ n*y^2 = g*(x+y)*w+1 ∧ z+g*v = x*n ∧
    z^2 = g^2*v*w+n ∧ 3 ≤ z.primeFactors.card ∧
    8 ≤ (g*x*y*z).primeFactors.card ∧ a*(c+v)*c = g*x*y*z ∧ a=g*y ∧
    2*w < g*x ∧ w = v+n*d ∧ (∀ m : ℕ, m^2 ≠ v*w) ∧
    (∃ i j : ℕ, i*j=y ∧ i.Coprime j ∧ 1 < i ∧ 1 < j ∧ i^2 < g*y ∧ j^2 < g*(x+y)) ∧
    (2*c+v)^2 = v^2+4*x*z ∧ (2*r+w)^2 = w^2+4*y*z := by
  have hA := h.1.2.2
  have hP := k.1.2.2
  have hp' := k.1.2.1
  have hp : 0 < p := by omega
  have e1 : (c+v)*c=a*v+1 := by nlinarith only [hA]
  have e2 : (r+w)*r=p*w+1 := by nlinarith only [hP]
  have e3 : a^2*v+a=p^2*w+p := by
    nlinarith only [he,congrArg (· * a) e1,congrArg (· * p) e2]
  obtain ⟨g,x,y,z,hg,hx,hxy,cp,hpx,hay,hxz,hyz⟩ := maxCoordinates hp hpa he
  have hz : 0 < z := by by_contra! h0; rw [show z=0 by omega,mul_zero] at hxz; omega
  have h1 : x*z=g*y*v+1 := by rw [← hxz,e1,hay]
  have h2 : y*z=g*x*w+1 := by rw [← hyz,e2,hpx]
  obtain ⟨n,hzv,hzw,hv1,hw1,hnz⟩ := integralSlope cp hx h1 h2
  have hwp : 2*w < g*x := by omega
  obtain ⟨hn,hng⟩ := slopeBounds hxy hg hwp hv1 hw1
  obtain ⟨d,hd0,hy,hvw'⟩ := stepSizes hg hxy h1 h2 hzv hzw
  obtain ⟨hlo,h24⟩ := traceGap hcr hw (by omega) hA hP he e3
  have hg' : a+v-(p+w)=(g^2-n)*d := by
    rw [hpx,hay,hy,hvw',Nat.sub_mul]
    have e : g*(x+g*d)+v=g*x+v+g^2*d := by ring
    rw [e]
    omega
  rw [hg'] at hlo h24
  have hcop := slopeCoprime hv1
  obtain ⟨h7,h4⟩ := minSize hd0 hn hlo
  have hprod : a*(c+v)*c=g*x*y*z := by rw [hay,mul_assoc,hxz]; ring
  have h8 := hd.trans (Hik.prime_cells h k)
  rw [hprod] at h8
  have hgap : x+g ≤ y := by
    have := Nat.mul_le_mul_left g hd0
    omega
  have hsplit := splitMaximum h k he hpa hay hpx hx hgap ⟨z,hyz⟩
  refine ⟨g,x,y,z,n,d,hg,hx,hxy,cp,hd0,hy,hn,hng,hcop,h7,h4,
    gapDivisor hy hvw' hv1 hzv h4 hx,hlo,h24,hv1,hw1,hzv,hnz,
    corePrimes h k cp hz hxz hyz hd,h8,hprod,hay,hwp,hvw',noSquare hv hpa e3,hsplit,?_,?_⟩
  · nlinarith only [hxz]
  · nlinarith only [hyz]

theorem baseRecovery {x y z n g v : ℕ} (hx : 0 < x) (hxy : x < y) (hv : 0 < v)
    (hsmall : n < x+y) (h : n*x^2 = g*(x+y)*v+1) (hz : z+g*v = x*n) :
    (((x^2:ℕ) : ZMod (x+y))⁻¹).val = n ∧
    (n*x*y+1)/(x+y) = z ∧ z < x*y ∧
    (n*x^2-1)/(x+y)/v = g := by
  have hs : 0 < x+y := by omega
  have h' : n*x^2 = (x+y)*(g*v)+1 := by rw [h]; ring
  have e : n*x*y+1 = (x+y)*z := by
    nlinarith only [h,congrArg (· * (x+y)) hz]
  refine ⟨canonical hsmall h', ?_, ?_, ?_⟩
  · rw [e, Nat.mul_div_cancel_left _ hs]
  · have h2 : 1 < x*y := by nlinarith
    by_contra! hf
    nlinarith only [e,Nat.mul_le_mul_left (x+y) hf,h2,
      Nat.mul_le_mul_right (x*y) (show n+1 ≤ x+y by omega)]
  · rw [h',Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hs,Nat.mul_div_cancel _ hv]

theorem liftedRecovery {g x y d n w : ℕ}
    (hg : 0 < g) (hx : 0 < x) (hxy : x < y) (hd : 0 < d) (hy : y=x+g*d)
    (hw : 2*w < g*x) (hny : n*y^2 = g*(x+y)*w+1)
    (hh : x+y ≤ n) (hng : n < g^2) :
    n < g*(x+y) ∧ 8*d < g ∧ 2*y < g^2 ∧
    8*(n/(x+y))*d < g ∧ 2*(n/(x+y))*y^2 < g^2*x := by
  have hgs : g < x+y := by
    have hg1 : g*1 ≤ g*d := Nat.mul_le_mul_left g hd
    omega
  have hl : n < g*(x+y) := by nlinarith only [hng,Nat.mul_lt_mul_of_pos_left hgs hg]
  obtain ⟨h1,h2⟩ := liftBound hg hx hxy hy hw hny 1 (by simpa using hh)
  obtain ⟨h3,h4⟩ := liftBound hg hx hxy hy hw hny _ (Nat.div_mul_le_self n (x+y))
  refine ⟨hl,by simpa using h2,?_,h4,h3⟩
  by_contra! hbad
  nlinarith only [h1,Nat.mul_le_mul_right x hbad, Nat.mul_le_mul_left y hxy.le]

/-- For the least residue, the coprime pair fixes the cofactor z.
A divisor of xz fixes the scale. Only the quadratic on the other side remains. -/
def H1 : Prop := ∀ x y : ℕ, 0 < x → x < y → x.Coprime y →
  let s := x+y
  let n := (((x^2:ℕ) : ZMod s)⁻¹).val
  let z := (n*x*y+1)/s
  0 < n → z < x*y → 3 ≤ z.primeFactors.card →
  ∀ c : ℕ, 2 ≤ c → c ∣ x*z →
  let v := x*z/c-c
  0 < v → v < c →
  let g := (n*x^2-1)/s/v
  let d := (y-x)/g
  let w := v+n*d
  0 < g → 0 < d → y=x+g*d → n < g^2 → g.Coprime n →
  (∃ i j : ℕ, i*j=y ∧ i.Coprime j ∧ 1 < i ∧ 1 < j ∧ i^2 < g*y ∧ j^2 < g*(x+y)) →
  7 ≤ g*d → 4 < (g*d)^2*n → s ∣ (g*d)^2*n-4 →
  48 ≤ (g^2-n)*d → 24 ∣ (g^2-n)*d →
  n*x^2=g*s*v+1 → z^2=g^2*v*w+n →
  2*w < g*x → (∀ m : ℕ, m^2 ≠ v*w) →
  (∀ m : ℕ, m^2 ≠ w*(g*y-c)) → (∀ m : ℕ, m^2 ≠ w*(g*y+(c+v))) →
  10000000000 < g*x*y*z → 8 ≤ (g*x*y*z).primeFactors.card →
  (w^2+4*y*z).sqrt^2 ≠ w^2+4*y*z

/-- A positive lift forces a finite test at each scale g. The increment d
is below g/8 and x+gd is below half the square of g. -/
def H2 : Prop := ∀ g d x : ℕ, 0 < d → 8*d < g → 0 < x →
  let y := x+g*d
  2*y < g^2 → x.Coprime y →
  let s := x+y
  let n := (((x^2:ℕ) : ZMod (g*s))⁻¹).val
  let k := n/s
  s ≤ n → n < g^2 → g.Coprime n →
  8*k*d < g → 2*k*y^2 < g^2*x →
  (∃ i j : ℕ, i*j=y ∧ i.Coprime j ∧ 1 < i ∧ 1 < j ∧ i^2 < g*y ∧ j^2 < g*(x+y)) →
  7 ≤ g*d → 4 < (g*d)^2*n → s ∣ (g*d)^2*n-4 →
  48 ≤ (g^2-n)*d → 24 ∣ (g^2-n)*d →
  let v := (n*x^2-1)/(g*s)
  let w := (n*y^2-1)/(g*s)
  let z := x*n-g*v
  0 < v → w=v+n*d → 2*w < g*x →
  z^2=g^2*v*w+n → (∀ m : ℕ, m^2 ≠ v*w) →
  3 ≤ z.primeFactors.card → 10000000000 < g*x*y*z → 8 ≤ (g*x*y*z).primeFactors.card →
  (v^2+4*x*z).sqrt^2 = v^2+4*x*z → (w^2+4*y*z).sqrt^2 ≠ w^2+4*y*z

theorem squareCheck {D t : ℕ} (ht : t^2 = D) : D.sqrt^2=D := by
  rw [← ht, pow_two t, Nat.sqrt_eq, pow_two]

theorem main : H1 → H2 → OMA.R_mo_161095_R1.H2 := by
  intro left right
  intro c r v w hc hcr hv hvc hvw hwr hvd hwd _ _
  dsimp only
  intro hP hpa _ hd he
  have ha := fromDivisor hc hv hvc hvd
  have hp := fromDivisor (by omega : 2 ≤ r) (by omega : 0 < w) hwr hwd
  obtain ⟨g,x,y,z,n,d,hg,hx,hxy,cp,hd0,hy,hn,hng,hcop,h7,h4,hs,h48,h24,
    h1,h2,hz,hnz,h3,h8,hprod,hay,hwp,hvw',hm,hsplit,hL,hR⟩ :=
    collisionData hcr hv hvw hwr hpa ha hp he hd
  rw [hprod] at hP
  by_cases small : n < x+y
  · obtain ⟨hi,heq,hlt,hg'⟩ := baseRecovery hx hxy hv small h1 hz
    have hc' : (c+v)*c=x*z := by nlinarith only [hL]
    have hcv : x*z/c-c=v := by
      rw [← hc',Nat.mul_div_cancel _ (by omega : 0 < c)]
      omega
    have hcdiv : c ∣ x*z := ⟨c+v,by rw [← hc',mul_comm]⟩
    have hd' : (y-x)/g=d := by rw [hy,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ hg]
    have hleft := left x y hx hxy cp
    dsimp only at hleft
    rw [hi,heq] at hleft
    specialize hleft hn hlt h3 c hc hcdiv
    rw [hcv,hg',hd',← hvw'] at hleft
    obtain ⟨hu,hb⟩ := extraSquares ha hp he hcr hvw
    rw [hay] at hu hb
    exact hleft hv hvc hg hd0 hy hng hcop hsplit h7 h4 hs h48 h24 h1 hnz hwp hm hu hb hP h8
      (squareCheck hR)
  · have hbig := le_of_not_gt small
    obtain ⟨hgx,hl,hyb,hk,hk'⟩ := liftedRecovery hg hx hxy hd0 hy hwp h2 hbig hng
    have hni := canonical hgx h1
    obtain ⟨hve,hwe,hze⟩ := recover hx hg h1 h2 hz
    have hright := right g d x hd0 hl hx
    dsimp only at hright
    rw [← hy,hni,hve,hwe,hze] at hright
    exact hright hyb cp hbig hng hcop hk hk' hsplit h7 h4 hs h48 h24 hv hvw' hwp hnz hm h3 hP h8
      (squareCheck hL) (squareCheck hR)

end OMA.R_mo_161095_R1_H2_R1
