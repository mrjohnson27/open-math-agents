import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2_H1_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
-- Scott Patterson with OpenAI Codex, adapted from sun-consecutive-lcm 5cb1ddc.
-- Uses the free divisor argument from SunReduction, with prior work by @yxchen-leo and @para1lel.
open Finset
def SunWeight (k n : ℕ) : Prop :=
  ∃ r :ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i)*r + (∑ i, a i*i.val) = n
namespace OMA.R_mo_507228_c2_R2
theorem product_identity {k r : ℕ} (hr : 0 < r) (i : Fin k) :
    (r + i.val) * (∏ j ∈ univ.erase i, (r+j.val)) = k.factorial * ((r - 1) + k).choose k := by
  rw [Finset.mul_prod_erase _ (fun j : Fin k => r + j.val) (mem_univ i)]
  rw [Fin.prod_univ_eq_prod_range (fun j => r + j),
    ← Nat.ascFactorial_eq_prod_range, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.sub_add_cancel hr]

private lemma two_multiples {k r q : ℕ} {i j : Fin k} (hij : i ≠ j)
    (hi : q ∣ r + i.val) (hj : q ∣ r + j.val) :
    ∃ s : ℕ, 0 < s ∧ s + q ≤ k ∧ q ∣ r + s - 1 := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hq := Nat.le_of_dvd (show 0 < r + j.val - (r + i.val) by omega) (Nat.dvd_sub hj hi)
    exact ⟨i.val + 1, by omega, by omega, by rw [show r + (i.val + 1) - 1 = r + i.val by omega]; exact hi⟩
  · have hq := Nat.le_of_dvd (show 0 < r + i.val - (r + j.val) by omega) (Nat.dvd_sub hi hj)
    exact ⟨j.val + 1, by omega, by omega, by rw [show r + (j.val + 1) - 1 = r + j.val by omega]; exact hj⟩

private lemma carry {n k s q : ℕ} (hs : 0 < s) (ht : s + q ≤ k)
    (hd : q ∣ n + s) (hq : k < 2*q) : q ≤ k % q + n % q := by
  have h : q ≤ n % q + s := by
    by_contra! h'
    have e := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show s < q by omega), Nat.mod_eq_of_lt h'] at e
    omega
  rw [Nat.mod_eq_sub_mod (show q ≤ k by omega),
    Nat.mod_eq_of_lt (show k - q < q by omega)]
  omega

private lemma carry_factor {r k s p e : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hs : 0 < s) (ht : s + p^e ≤ k) (hd : p^e ∣ r + s - 1)
    (hq : k < 2*p^e) :
    0 < (((r-1)+k).choose k).factorization p := by
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at ht hq
    omega
  have hde : p^e ∣ (r - 1) + s := by rw [show r - 1 + s = r + s - 1 by omega]; exact hd
  let b := Nat.log p (r - 1 + k) + e + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (r - 1 + k) < b by dsimp [b]; omega)]
  apply Finset.card_pos.mpr
  exact ⟨e, mem_filter.mpr ⟨mem_Ico.mpr ⟨he, by dsimp [b]; omega⟩, carry hs ht hde hq⟩⟩

/-- If h*d divides the factorial for every h up to half the length,
then every prime below k occurs to sufficient order in the complement. -/
theorem short_bound {k d r p : ℕ} {i : Fin k} (hr : 0 < r) (h : ∀ p : ℕ, p.Prime → p < k →
      ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial)
    (hp : p.Prime) (hlt : p < k) :
    d.factorization p ≤ ((∏ j ∈ univ.erase i, (r+j.val))).factorization p := by
  obtain ⟨j,hji,hmax⟩ := h p hp hlt
  let e := (r + i.val).factorization p
  have hi : p^e ∣ r + i.val := Nat.ordProj_dvd _ _
  have hj : p^e ∣ r + j.val := (Nat.pow_dvd_pow p hmax).trans (Nat.ordProj_dvd _ _)
  obtain ⟨s,hs,ht,hd⟩ := two_multiples hji hj hi
  have lower (a : ℕ) (ha : p^a ≤ k/2) :
      a + d.factorization p ≤ k.factorial.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), pow_add]
    exact (mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd _ _)).trans
      (hD _ (pow_pos hp.pos _) ha)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  have heq : e + ((∏ j ∈ univ.erase i, (r+j.val))).factorization p =
      k.factorial.factorization p + (((r-1)+k).choose k).factorization p := by
    have eq := congrArg (fun a : ℕ => a.factorization p) (product_identity hr i)
    change ((r + i.val) * (∏ j ∈ univ.erase i, (r+j.val))).factorization p = (k.factorial * ((r-1+k).choose k)).factorization p at eq
    rw [Nat.factorization_mul (by omega) hco.ne', Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne', Finsupp.add_apply,
      Finsupp.add_apply] at eq
    exact eq
  by_cases hb : p^e ≤ k/2
  · have := lower e hb
    omega
  have hc := carry_factor hp hr hs ht hd (by omega)
  have h1 : 0 < e := by
    by_contra! he
    rw [show e = 0 by omega, pow_zero] at ht hb
    omega
  have h2 : p^(e-1) ≤ k/2 := by
    have hmul := Nat.mul_le_mul_left (p^(e-1)) hp.two_le
    rw [← pow_succ, Nat.sub_add_cancel h1] at hmul
    omega
  have := lower _ h2
  omega

/-- The criterion suffices at every free site in every positive block. -/
theorem universal_of_multiples {k d : ℕ} (hm : d ∣ (k-1).factorial)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial) :
    ∀ r : ℕ, 0 < r → ∀ i : Fin k,
      (∀ p : ℕ, p.Prime → p < k →
        ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p) →
      d ∣ (∏ j ∈ univ.erase i, (r+j.val)) := by
  intro r hr i hi
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hm (Nat.factorial_pos _)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hlt : p < k
    · exact short_bound hr hi hD hp hlt
    have hle := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
    have hzero : (k - 1).factorial.factorization p = 0 :=
      Nat.factorization_factorial_eq_zero_of_lt (by have := hp.pos; omega)
    exact hle.trans (hzero.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime d hp).le.trans (Nat.zero_le _)

private lemma half_dvd (k : ℕ) : (Icc 1 (k/2)).lcm (id : ℕ → ℕ) ∣ k.factorial := by
  apply Finset.lcm_dvd
  intro h hh
  obtain ⟨ha,hb⟩ := mem_Icc.mp hh
  exact Nat.dvd_factorial (m := h) ha (by omega)

/-- The lower envelope for free complementary products. -/
theorem free_divisor {r k : ℕ} (hr : 0 < r) (i : Fin k)
    (h : ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
         (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id) ∣
      (∏ j ∈ univ.erase i, (r+j.val)) := by
  refine universal_of_multiples (Nat.gcd_dvd_left _ _) ?_ r hr i h
  intro x hx hy
  have hv : x ∣ (Icc 1 (k/2)).lcm (id : ℕ → ℕ) :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hx,hy⟩)
  exact (mul_dvd_mul hv (dvd_refl _)).trans
    ((Nat.dvd_div_iff_mul_dvd (half_dvd k)).mp (Nat.gcd_dvd_right _ _))

end OMA.R_mo_507228_c2_R2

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

-- SunMasks18
section

namespace SunPack

def plan18 : Plan :=
  ⟨⟨149448499200,1006,
    0x20000000000000000000000000000000000040000000000000000000000000000000000000000000000008000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000200000000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000400000000000000000000000000000001000000000000100000000000000008000000000000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000040000000000000000000000000000000000000000000000000000000001000000000000000000000000010000000000000000000000200000000000000000008000000000000000000000000000040000000000000000000000000000000100000000000000000000000001000000000000000000000000000000000000001000000000000000000000000000000004000001000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000200100000000000000000000000001000000000000000080000000000000000000000000000000000100000040000010000000000000000000000200000000000000000000000000000000000000000000000000000000008000000001000000000000000000000000000000000000001000000000000000000000000000000004000001000000000000000000000000010000000000000000000000000000000040000000000000000001000000000000000000000000010000000000000000000000000000000000000000000000000001000000000000000000040000000000000000000000000000200000000000000000000000000001000000000000100000000000000008000000000000000000000100000000000000000000000000000000400000000000040000000000000000001000000000000000000000000000000000000001000000000200000000000000010000000000000000000000000100000000000000000000000001000000000000000000000000000008000000000000000000000000000040000000000000000001000000000000000000000000000000000000001000000000000000000040000000000000000000000800000000000000040000010000000000000000000000000100000000000000000000000001000000000200000000000000000000000000001000000000000100000000000000000000000000000000000200000000000000010000000000001000000000000000000040000000000000002001000000000000000000040000000000000000000000000000000000000000000010000000000001000000000000000000000000010008004000000000000000000000000000000000000000000001000000000000000000040000000000000002001000000000000100000000000000008000000001000000000000100000000000000000000000001000000000200000000000000000000000000001000000400000000000000000010000000000000000800000200000000040000000000000000001000000000000100000000000010000000000001000000000000000000000000000008000000001000000000000000000040000000008000000000000000000200100000000000010000000000001000000000000000000040000010000000000000000000000000100000040000000008000000001000000000200000000000000000000004000001000000000000100080000000000000000000001000000000200000000040000010000000000001000000400000000000040000000000000000001000800000000100000000000000008000000001000000400000100000040000000000000000001000000000200000000000000010000004000001000000000200100000000000010008000000001000000000000000080040000010000000000001000000000200100000040020000008000000001000000400000000000040020010008000000001000000000000100080040000010000004000001000000000200100000040000010008000000001000800000200100000040000010008004002001000000400200100000040000010008004002001000800400200100080040020010008004002000,
    0x200100080040020010008004002001000800400200100080040000010000004002001000000400200100080040000010000004002000000800400000000080040000010000004002000000000400000100000040000010008004000000000000400000000080040020010000000000001000000400000000080000020010000004002000000000400000000000040000010008000000000000000400000000080040000000000004002000000000400000100000040000000000000002000000000400000000000000000010000004000001000000400000000080000000000000004000000000800400000000000000000010000000000001000000400000000000040000010000000002000000000400000000000000000000008004000000000000400000100000000000000000000002000000000400000000080000000010000004000000000000000000000000040000010000000000000000000400000000000040000000000004002000000000000000000080000000010000000000000000000400000000080000000000000000000000000000400000000000040000000000004000000000000400000000000000000010000000002000000800000000000000040000000000000000001000000400000000000000000000000000002000000000400000000000000000000000004000000000000400000000080000000000000004000000000000400200000000000000010000000000000000000400000000000000000000000000000000000000000000100080040000000000000000000000000400000000000040000000000000000000000000000000000000000000010000000000000000000400200000000000000010000000000000000000400000000000040000000000000002000000000000000000000000000000000004000000000000400000000000000000000000000002000000000400000000000000000000000004000000000000000000000000040000010000000000000000800000000000000000000010000000000000000000400000000000000000000000000000000000000400000000000000000010000000000000000000000000000080000000000000000000000000000400000000000000000000000004000000000000000000000000040000000000000002000000000400000000000000000000000000000000000000400000000000000000010000000000001000000000000000000000000000000004000000000000000000000080000000000000004000000000000400000000000000000000000000002000000000000000000000000000010000000000000000000400000000000000000000000000000000000000000000000000040000000000000000000000000400000000000000000010000000000000000000000000000000040000000000000000000000000400000100000000000000000000000000000000400000000000000000000000000000000000000400000000080000000000000000000000000000000000000000000000000000000002000000000000000000000040000010000004000000000000000000000000000000000008000000000000000400000000000000000000000004002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400000000000000000000000000000000000000400000100000000000000000000000000000000400000000000000000000000000000000000000400000000000000000000000004000000000000000000000000000000010000000000000000000000000000080000000000000000002000000000000000000000040000000000000000000000000400000000000000000000000000000000000000000000000000000000010000000000000000000400000000000000000000000000000000000000000000000000040000000000000000000000000000000000080000000000000004000000000000400000000000000000000000000000001000000000000000000000000000000000000000000000400000000000000000000000000000000000000400000000000000000000000000002000000000000000000000000000000000000000000000000400000000000000000000000000000000000000400000000080000000000000000000000000000000000000000000000010000000000000000000000000000000000020000000000000000,
    0x7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff7ffbffdffefff⟩,
  128,1660,27,2,16,6120,
  0x10008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100080040020010008004002001000800400200100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

end SunPack
end

-- SunGood18
section

namespace SunPack

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
theorem good18 : Good plan18 := ofMaskCheck (by decide +kernel)
end SunPack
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

-- SunCheck19Part01
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_256 : batch plan19 256 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_259 : batch plan19 259 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_262 : batch plan19 262 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_265 : batch plan19 265 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_268 : batch plan19 268 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_271 : batch plan19 271 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_274 : batch plan19 274 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_277 : batch plan19 277 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_280 : batch plan19 280 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_283 : batch plan19 283 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_286 : batch plan19 286 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_289 : batch plan19 289 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_1 : RangeOK plan19 256 292 :=
  (stitch (stitch (stitch (ofBatch line19_256) (stitch (ofBatch line19_259) (ofBatch line19_262))) (stitch (ofBatch line19_265) (stitch (ofBatch line19_268) (ofBatch line19_271)))) (stitch (stitch (ofBatch line19_274) (stitch (ofBatch line19_277) (ofBatch line19_280))) (stitch (ofBatch line19_283) (stitch (ofBatch line19_286) (ofBatch line19_289)))))

end SunPack
end

-- SunCheck19Part02
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_292 : batch plan19 292 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_295 : batch plan19 295 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_298 : batch plan19 298 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_301 : batch plan19 301 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_304 : batch plan19 304 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_307 : batch plan19 307 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_310 : batch plan19 310 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_313 : batch plan19 313 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_316 : batch plan19 316 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_319 : batch plan19 319 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_322 : batch plan19 322 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_325 : batch plan19 325 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_2 : RangeOK plan19 292 328 :=
  (stitch (stitch (stitch (ofBatch line19_292) (stitch (ofBatch line19_295) (ofBatch line19_298))) (stitch (ofBatch line19_301) (stitch (ofBatch line19_304) (ofBatch line19_307)))) (stitch (stitch (ofBatch line19_310) (stitch (ofBatch line19_313) (ofBatch line19_316))) (stitch (ofBatch line19_319) (stitch (ofBatch line19_322) (ofBatch line19_325)))))

end SunPack
end

-- SunCheck19Part03
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_328 : batch plan19 328 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_331 : batch plan19 331 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_334 : batch plan19 334 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_337 : batch plan19 337 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_340 : batch plan19 340 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_343 : batch plan19 343 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_346 : batch plan19 346 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_349 : batch plan19 349 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_352 : batch plan19 352 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_355 : batch plan19 355 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_358 : batch plan19 358 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_361 : batch plan19 361 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_3 : RangeOK plan19 328 364 :=
  (stitch (stitch (stitch (ofBatch line19_328) (stitch (ofBatch line19_331) (ofBatch line19_334))) (stitch (ofBatch line19_337) (stitch (ofBatch line19_340) (ofBatch line19_343)))) (stitch (stitch (ofBatch line19_346) (stitch (ofBatch line19_349) (ofBatch line19_352))) (stitch (ofBatch line19_355) (stitch (ofBatch line19_358) (ofBatch line19_361)))))

end SunPack
end

-- SunCheck19Part04
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_364 : batch plan19 364 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_367 : batch plan19 367 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_370 : batch plan19 370 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_373 : batch plan19 373 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_376 : batch plan19 376 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_379 : batch plan19 379 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_382 : batch plan19 382 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_385 : batch plan19 385 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_388 : batch plan19 388 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_391 : batch plan19 391 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_394 : batch plan19 394 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_397 : batch plan19 397 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_4 : RangeOK plan19 364 400 :=
  (stitch (stitch (stitch (ofBatch line19_364) (stitch (ofBatch line19_367) (ofBatch line19_370))) (stitch (ofBatch line19_373) (stitch (ofBatch line19_376) (ofBatch line19_379)))) (stitch (stitch (ofBatch line19_382) (stitch (ofBatch line19_385) (ofBatch line19_388))) (stitch (ofBatch line19_391) (stitch (ofBatch line19_394) (ofBatch line19_397)))))

end SunPack
end

-- SunCheck19Part05
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_400 : batch plan19 400 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_403 : batch plan19 403 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_406 : batch plan19 406 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_409 : batch plan19 409 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_412 : batch plan19 412 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_415 : batch plan19 415 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_418 : batch plan19 418 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_421 : batch plan19 421 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_424 : batch plan19 424 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_427 : batch plan19 427 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_430 : batch plan19 430 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_433 : batch plan19 433 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_5 : RangeOK plan19 400 436 :=
  (stitch (stitch (stitch (ofBatch line19_400) (stitch (ofBatch line19_403) (ofBatch line19_406))) (stitch (ofBatch line19_409) (stitch (ofBatch line19_412) (ofBatch line19_415)))) (stitch (stitch (ofBatch line19_418) (stitch (ofBatch line19_421) (ofBatch line19_424))) (stitch (ofBatch line19_427) (stitch (ofBatch line19_430) (ofBatch line19_433)))))

end SunPack
end

-- SunCheck19Part06
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_436 : batch plan19 436 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_439 : batch plan19 439 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_442 : batch plan19 442 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_445 : batch plan19 445 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_448 : batch plan19 448 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_451 : batch plan19 451 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_454 : batch plan19 454 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_457 : batch plan19 457 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_460 : batch plan19 460 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_463 : batch plan19 463 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_466 : batch plan19 466 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_469 : batch plan19 469 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_6 : RangeOK plan19 436 472 :=
  (stitch (stitch (stitch (ofBatch line19_436) (stitch (ofBatch line19_439) (ofBatch line19_442))) (stitch (ofBatch line19_445) (stitch (ofBatch line19_448) (ofBatch line19_451)))) (stitch (stitch (ofBatch line19_454) (stitch (ofBatch line19_457) (ofBatch line19_460))) (stitch (ofBatch line19_463) (stitch (ofBatch line19_466) (ofBatch line19_469)))))

end SunPack
end

-- SunCheck19Part07
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_472 : batch plan19 472 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_475 : batch plan19 475 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_478 : batch plan19 478 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_481 : batch plan19 481 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_484 : batch plan19 484 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_487 : batch plan19 487 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_490 : batch plan19 490 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_493 : batch plan19 493 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_496 : batch plan19 496 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_499 : batch plan19 499 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_502 : batch plan19 502 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_505 : batch plan19 505 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_7 : RangeOK plan19 472 508 :=
  (stitch (stitch (stitch (ofBatch line19_472) (stitch (ofBatch line19_475) (ofBatch line19_478))) (stitch (ofBatch line19_481) (stitch (ofBatch line19_484) (ofBatch line19_487)))) (stitch (stitch (ofBatch line19_490) (stitch (ofBatch line19_493) (ofBatch line19_496))) (stitch (ofBatch line19_499) (stitch (ofBatch line19_502) (ofBatch line19_505)))))

end SunPack
end

-- SunCheck19Part08
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_508 : batch plan19 508 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_511 : batch plan19 511 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_514 : batch plan19 514 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_517 : batch plan19 517 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_520 : batch plan19 520 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_523 : batch plan19 523 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_526 : batch plan19 526 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_529 : batch plan19 529 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_532 : batch plan19 532 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_535 : batch plan19 535 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_538 : batch plan19 538 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_541 : batch plan19 541 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_8 : RangeOK plan19 508 544 :=
  (stitch (stitch (stitch (ofBatch line19_508) (stitch (ofBatch line19_511) (ofBatch line19_514))) (stitch (ofBatch line19_517) (stitch (ofBatch line19_520) (ofBatch line19_523)))) (stitch (stitch (ofBatch line19_526) (stitch (ofBatch line19_529) (ofBatch line19_532))) (stitch (ofBatch line19_535) (stitch (ofBatch line19_538) (ofBatch line19_541)))))

end SunPack
end

-- SunCheck19Part09
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_544 : batch plan19 544 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_547 : batch plan19 547 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_550 : batch plan19 550 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_553 : batch plan19 553 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_556 : batch plan19 556 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_559 : batch plan19 559 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_562 : batch plan19 562 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_565 : batch plan19 565 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_568 : batch plan19 568 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_571 : batch plan19 571 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_574 : batch plan19 574 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_577 : batch plan19 577 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_9 : RangeOK plan19 544 580 :=
  (stitch (stitch (stitch (ofBatch line19_544) (stitch (ofBatch line19_547) (ofBatch line19_550))) (stitch (ofBatch line19_553) (stitch (ofBatch line19_556) (ofBatch line19_559)))) (stitch (stitch (ofBatch line19_562) (stitch (ofBatch line19_565) (ofBatch line19_568))) (stitch (ofBatch line19_571) (stitch (ofBatch line19_574) (ofBatch line19_577)))))

end SunPack
end

-- SunCheck19Part10
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_580 : batch plan19 580 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_583 : batch plan19 583 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_586 : batch plan19 586 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_589 : batch plan19 589 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_592 : batch plan19 592 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_595 : batch plan19 595 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_598 : batch plan19 598 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_601 : batch plan19 601 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_604 : batch plan19 604 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_607 : batch plan19 607 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_610 : batch plan19 610 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_613 : batch plan19 613 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_10 : RangeOK plan19 580 616 :=
  (stitch (stitch (stitch (ofBatch line19_580) (stitch (ofBatch line19_583) (ofBatch line19_586))) (stitch (ofBatch line19_589) (stitch (ofBatch line19_592) (ofBatch line19_595)))) (stitch (stitch (ofBatch line19_598) (stitch (ofBatch line19_601) (ofBatch line19_604))) (stitch (ofBatch line19_607) (stitch (ofBatch line19_610) (ofBatch line19_613)))))

end SunPack
end

-- SunCheck19Part11
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_616 : batch plan19 616 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_619 : batch plan19 619 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_622 : batch plan19 622 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_625 : batch plan19 625 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_628 : batch plan19 628 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_631 : batch plan19 631 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_634 : batch plan19 634 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_637 : batch plan19 637 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_640 : batch plan19 640 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_643 : batch plan19 643 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_646 : batch plan19 646 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_649 : batch plan19 649 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_11 : RangeOK plan19 616 652 :=
  (stitch (stitch (stitch (ofBatch line19_616) (stitch (ofBatch line19_619) (ofBatch line19_622))) (stitch (ofBatch line19_625) (stitch (ofBatch line19_628) (ofBatch line19_631)))) (stitch (stitch (ofBatch line19_634) (stitch (ofBatch line19_637) (ofBatch line19_640))) (stitch (ofBatch line19_643) (stitch (ofBatch line19_646) (ofBatch line19_649)))))

end SunPack
end

-- SunCheck19Part12
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_652 : batch plan19 652 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_655 : batch plan19 655 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_658 : batch plan19 658 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_661 : batch plan19 661 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_664 : batch plan19 664 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_667 : batch plan19 667 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_670 : batch plan19 670 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_673 : batch plan19 673 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_676 : batch plan19 676 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_679 : batch plan19 679 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_682 : batch plan19 682 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_685 : batch plan19 685 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_12 : RangeOK plan19 652 688 :=
  (stitch (stitch (stitch (ofBatch line19_652) (stitch (ofBatch line19_655) (ofBatch line19_658))) (stitch (ofBatch line19_661) (stitch (ofBatch line19_664) (ofBatch line19_667)))) (stitch (stitch (ofBatch line19_670) (stitch (ofBatch line19_673) (ofBatch line19_676))) (stitch (ofBatch line19_679) (stitch (ofBatch line19_682) (ofBatch line19_685)))))

end SunPack
end

-- SunCheck19Part13
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_688 : batch plan19 688 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_691 : batch plan19 691 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_694 : batch plan19 694 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_697 : batch plan19 697 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_700 : batch plan19 700 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_703 : batch plan19 703 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_706 : batch plan19 706 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_709 : batch plan19 709 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_712 : batch plan19 712 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_715 : batch plan19 715 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_718 : batch plan19 718 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_721 : batch plan19 721 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_13 : RangeOK plan19 688 724 :=
  (stitch (stitch (stitch (ofBatch line19_688) (stitch (ofBatch line19_691) (ofBatch line19_694))) (stitch (ofBatch line19_697) (stitch (ofBatch line19_700) (ofBatch line19_703)))) (stitch (stitch (ofBatch line19_706) (stitch (ofBatch line19_709) (ofBatch line19_712))) (stitch (ofBatch line19_715) (stitch (ofBatch line19_718) (ofBatch line19_721)))))

end SunPack
end

-- SunCheck19Part14
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_724 : batch plan19 724 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_727 : batch plan19 727 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_730 : batch plan19 730 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_733 : batch plan19 733 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_736 : batch plan19 736 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_739 : batch plan19 739 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_742 : batch plan19 742 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_745 : batch plan19 745 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_748 : batch plan19 748 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_751 : batch plan19 751 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_754 : batch plan19 754 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_757 : batch plan19 757 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_14 : RangeOK plan19 724 760 :=
  (stitch (stitch (stitch (ofBatch line19_724) (stitch (ofBatch line19_727) (ofBatch line19_730))) (stitch (ofBatch line19_733) (stitch (ofBatch line19_736) (ofBatch line19_739)))) (stitch (stitch (ofBatch line19_742) (stitch (ofBatch line19_745) (ofBatch line19_748))) (stitch (ofBatch line19_751) (stitch (ofBatch line19_754) (ofBatch line19_757)))))

end SunPack
end

-- SunCheck19Part15
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_760 : batch plan19 760 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_763 : batch plan19 763 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_766 : batch plan19 766 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_769 : batch plan19 769 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_772 : batch plan19 772 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_775 : batch plan19 775 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_778 : batch plan19 778 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_781 : batch plan19 781 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_784 : batch plan19 784 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_787 : batch plan19 787 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_790 : batch plan19 790 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_793 : batch plan19 793 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_15 : RangeOK plan19 760 796 :=
  (stitch (stitch (stitch (ofBatch line19_760) (stitch (ofBatch line19_763) (ofBatch line19_766))) (stitch (ofBatch line19_769) (stitch (ofBatch line19_772) (ofBatch line19_775)))) (stitch (stitch (ofBatch line19_778) (stitch (ofBatch line19_781) (ofBatch line19_784))) (stitch (ofBatch line19_787) (stitch (ofBatch line19_790) (ofBatch line19_793)))))

end SunPack
end

-- SunCheck19Part16
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_796 : batch plan19 796 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_799 : batch plan19 799 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_802 : batch plan19 802 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_805 : batch plan19 805 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_808 : batch plan19 808 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_811 : batch plan19 811 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_814 : batch plan19 814 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_817 : batch plan19 817 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_820 : batch plan19 820 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_823 : batch plan19 823 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_826 : batch plan19 826 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_829 : batch plan19 829 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_16 : RangeOK plan19 796 832 :=
  (stitch (stitch (stitch (ofBatch line19_796) (stitch (ofBatch line19_799) (ofBatch line19_802))) (stitch (ofBatch line19_805) (stitch (ofBatch line19_808) (ofBatch line19_811)))) (stitch (stitch (ofBatch line19_814) (stitch (ofBatch line19_817) (ofBatch line19_820))) (stitch (ofBatch line19_823) (stitch (ofBatch line19_826) (ofBatch line19_829)))))

end SunPack
end

-- SunCheck19Part17
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_832 : batch plan19 832 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_835 : batch plan19 835 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_838 : batch plan19 838 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_841 : batch plan19 841 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_844 : batch plan19 844 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_847 : batch plan19 847 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_850 : batch plan19 850 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_853 : batch plan19 853 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_856 : batch plan19 856 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_859 : batch plan19 859 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_862 : batch plan19 862 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_865 : batch plan19 865 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_17 : RangeOK plan19 832 868 :=
  (stitch (stitch (stitch (ofBatch line19_832) (stitch (ofBatch line19_835) (ofBatch line19_838))) (stitch (ofBatch line19_841) (stitch (ofBatch line19_844) (ofBatch line19_847)))) (stitch (stitch (ofBatch line19_850) (stitch (ofBatch line19_853) (ofBatch line19_856))) (stitch (ofBatch line19_859) (stitch (ofBatch line19_862) (ofBatch line19_865)))))

end SunPack
end

-- SunCheck19Part18
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_868 : batch plan19 868 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_871 : batch plan19 871 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_874 : batch plan19 874 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_877 : batch plan19 877 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_880 : batch plan19 880 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_883 : batch plan19 883 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_886 : batch plan19 886 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_889 : batch plan19 889 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_892 : batch plan19 892 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_895 : batch plan19 895 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_898 : batch plan19 898 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_901 : batch plan19 901 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_18 : RangeOK plan19 868 904 :=
  (stitch (stitch (stitch (ofBatch line19_868) (stitch (ofBatch line19_871) (ofBatch line19_874))) (stitch (ofBatch line19_877) (stitch (ofBatch line19_880) (ofBatch line19_883)))) (stitch (stitch (ofBatch line19_886) (stitch (ofBatch line19_889) (ofBatch line19_892))) (stitch (ofBatch line19_895) (stitch (ofBatch line19_898) (ofBatch line19_901)))))

end SunPack
end

-- SunCheck19Part19
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_904 : batch plan19 904 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_907 : batch plan19 907 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_910 : batch plan19 910 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_913 : batch plan19 913 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_916 : batch plan19 916 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_919 : batch plan19 919 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_922 : batch plan19 922 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_925 : batch plan19 925 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_928 : batch plan19 928 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_931 : batch plan19 931 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_934 : batch plan19 934 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_937 : batch plan19 937 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_19 : RangeOK plan19 904 940 :=
  (stitch (stitch (stitch (ofBatch line19_904) (stitch (ofBatch line19_907) (ofBatch line19_910))) (stitch (ofBatch line19_913) (stitch (ofBatch line19_916) (ofBatch line19_919)))) (stitch (stitch (ofBatch line19_922) (stitch (ofBatch line19_925) (ofBatch line19_928))) (stitch (ofBatch line19_931) (stitch (ofBatch line19_934) (ofBatch line19_937)))))

end SunPack
end

-- SunCheck19Part20
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_940 : batch plan19 940 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_943 : batch plan19 943 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_946 : batch plan19 946 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_949 : batch plan19 949 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_952 : batch plan19 952 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_955 : batch plan19 955 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_958 : batch plan19 958 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_961 : batch plan19 961 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_964 : batch plan19 964 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_967 : batch plan19 967 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_970 : batch plan19 970 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_973 : batch plan19 973 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_20 : RangeOK plan19 940 976 :=
  (stitch (stitch (stitch (ofBatch line19_940) (stitch (ofBatch line19_943) (ofBatch line19_946))) (stitch (ofBatch line19_949) (stitch (ofBatch line19_952) (ofBatch line19_955)))) (stitch (stitch (ofBatch line19_958) (stitch (ofBatch line19_961) (ofBatch line19_964))) (stitch (ofBatch line19_967) (stitch (ofBatch line19_970) (ofBatch line19_973)))))

end SunPack
end

-- SunCheck19Part21
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_976 : batch plan19 976 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_979 : batch plan19 979 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_982 : batch plan19 982 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_985 : batch plan19 985 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_988 : batch plan19 988 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_991 : batch plan19 991 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_994 : batch plan19 994 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_997 : batch plan19 997 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1000 : batch plan19 1000 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1003 : batch plan19 1003 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1006 : batch plan19 1006 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1009 : batch plan19 1009 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_21 : RangeOK plan19 976 1012 :=
  (stitch (stitch (stitch (ofBatch line19_976) (stitch (ofBatch line19_979) (ofBatch line19_982))) (stitch (ofBatch line19_985) (stitch (ofBatch line19_988) (ofBatch line19_991)))) (stitch (stitch (ofBatch line19_994) (stitch (ofBatch line19_997) (ofBatch line19_1000))) (stitch (ofBatch line19_1003) (stitch (ofBatch line19_1006) (ofBatch line19_1009)))))

end SunPack
end

-- SunCheck19Part22
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1012 : batch plan19 1012 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1015 : batch plan19 1015 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1018 : batch plan19 1018 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1021 : batch plan19 1021 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1024 : batch plan19 1024 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1027 : batch plan19 1027 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1030 : batch plan19 1030 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1033 : batch plan19 1033 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1036 : batch plan19 1036 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1039 : batch plan19 1039 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1042 : batch plan19 1042 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1045 : batch plan19 1045 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_22 : RangeOK plan19 1012 1048 :=
  (stitch (stitch (stitch (ofBatch line19_1012) (stitch (ofBatch line19_1015) (ofBatch line19_1018))) (stitch (ofBatch line19_1021) (stitch (ofBatch line19_1024) (ofBatch line19_1027)))) (stitch (stitch (ofBatch line19_1030) (stitch (ofBatch line19_1033) (ofBatch line19_1036))) (stitch (ofBatch line19_1039) (stitch (ofBatch line19_1042) (ofBatch line19_1045)))))

end SunPack
end

-- SunCheck19Part23
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1048 : batch plan19 1048 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1051 : batch plan19 1051 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1054 : batch plan19 1054 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1057 : batch plan19 1057 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1060 : batch plan19 1060 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1063 : batch plan19 1063 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1066 : batch plan19 1066 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1069 : batch plan19 1069 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1072 : batch plan19 1072 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1075 : batch plan19 1075 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1078 : batch plan19 1078 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1081 : batch plan19 1081 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_23 : RangeOK plan19 1048 1084 :=
  (stitch (stitch (stitch (ofBatch line19_1048) (stitch (ofBatch line19_1051) (ofBatch line19_1054))) (stitch (ofBatch line19_1057) (stitch (ofBatch line19_1060) (ofBatch line19_1063)))) (stitch (stitch (ofBatch line19_1066) (stitch (ofBatch line19_1069) (ofBatch line19_1072))) (stitch (ofBatch line19_1075) (stitch (ofBatch line19_1078) (ofBatch line19_1081)))))

end SunPack
end

-- SunCheck19Part24
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1084 : batch plan19 1084 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1087 : batch plan19 1087 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1090 : batch plan19 1090 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1093 : batch plan19 1093 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1096 : batch plan19 1096 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1099 : batch plan19 1099 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1102 : batch plan19 1102 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1105 : batch plan19 1105 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1108 : batch plan19 1108 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1111 : batch plan19 1111 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1114 : batch plan19 1114 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1117 : batch plan19 1117 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_24 : RangeOK plan19 1084 1120 :=
  (stitch (stitch (stitch (ofBatch line19_1084) (stitch (ofBatch line19_1087) (ofBatch line19_1090))) (stitch (ofBatch line19_1093) (stitch (ofBatch line19_1096) (ofBatch line19_1099)))) (stitch (stitch (ofBatch line19_1102) (stitch (ofBatch line19_1105) (ofBatch line19_1108))) (stitch (ofBatch line19_1111) (stitch (ofBatch line19_1114) (ofBatch line19_1117)))))

end SunPack
end

-- SunCheck19Part25
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1120 : batch plan19 1120 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1123 : batch plan19 1123 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1126 : batch plan19 1126 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1129 : batch plan19 1129 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1132 : batch plan19 1132 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1135 : batch plan19 1135 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1138 : batch plan19 1138 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1141 : batch plan19 1141 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1144 : batch plan19 1144 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1147 : batch plan19 1147 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1150 : batch plan19 1150 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1153 : batch plan19 1153 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_25 : RangeOK plan19 1120 1156 :=
  (stitch (stitch (stitch (ofBatch line19_1120) (stitch (ofBatch line19_1123) (ofBatch line19_1126))) (stitch (ofBatch line19_1129) (stitch (ofBatch line19_1132) (ofBatch line19_1135)))) (stitch (stitch (ofBatch line19_1138) (stitch (ofBatch line19_1141) (ofBatch line19_1144))) (stitch (ofBatch line19_1147) (stitch (ofBatch line19_1150) (ofBatch line19_1153)))))

end SunPack
end

-- SunCheck19Part26
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1156 : batch plan19 1156 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1159 : batch plan19 1159 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1162 : batch plan19 1162 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1165 : batch plan19 1165 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1168 : batch plan19 1168 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1171 : batch plan19 1171 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1174 : batch plan19 1174 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1177 : batch plan19 1177 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1180 : batch plan19 1180 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1183 : batch plan19 1183 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1186 : batch plan19 1186 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1189 : batch plan19 1189 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_26 : RangeOK plan19 1156 1192 :=
  (stitch (stitch (stitch (ofBatch line19_1156) (stitch (ofBatch line19_1159) (ofBatch line19_1162))) (stitch (ofBatch line19_1165) (stitch (ofBatch line19_1168) (ofBatch line19_1171)))) (stitch (stitch (ofBatch line19_1174) (stitch (ofBatch line19_1177) (ofBatch line19_1180))) (stitch (ofBatch line19_1183) (stitch (ofBatch line19_1186) (ofBatch line19_1189)))))

end SunPack
end

-- SunCheck19Part27
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1192 : batch plan19 1192 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1195 : batch plan19 1195 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1198 : batch plan19 1198 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1201 : batch plan19 1201 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1204 : batch plan19 1204 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1207 : batch plan19 1207 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1210 : batch plan19 1210 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1213 : batch plan19 1213 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1216 : batch plan19 1216 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1219 : batch plan19 1219 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1222 : batch plan19 1222 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1225 : batch plan19 1225 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_27 : RangeOK plan19 1192 1228 :=
  (stitch (stitch (stitch (ofBatch line19_1192) (stitch (ofBatch line19_1195) (ofBatch line19_1198))) (stitch (ofBatch line19_1201) (stitch (ofBatch line19_1204) (ofBatch line19_1207)))) (stitch (stitch (ofBatch line19_1210) (stitch (ofBatch line19_1213) (ofBatch line19_1216))) (stitch (ofBatch line19_1219) (stitch (ofBatch line19_1222) (ofBatch line19_1225)))))

end SunPack
end

-- SunCheck19Part28
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1228 : batch plan19 1228 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1231 : batch plan19 1231 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1234 : batch plan19 1234 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1237 : batch plan19 1237 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1240 : batch plan19 1240 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1243 : batch plan19 1243 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1246 : batch plan19 1246 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1249 : batch plan19 1249 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1252 : batch plan19 1252 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1255 : batch plan19 1255 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1258 : batch plan19 1258 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1261 : batch plan19 1261 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_28 : RangeOK plan19 1228 1264 :=
  (stitch (stitch (stitch (ofBatch line19_1228) (stitch (ofBatch line19_1231) (ofBatch line19_1234))) (stitch (ofBatch line19_1237) (stitch (ofBatch line19_1240) (ofBatch line19_1243)))) (stitch (stitch (ofBatch line19_1246) (stitch (ofBatch line19_1249) (ofBatch line19_1252))) (stitch (ofBatch line19_1255) (stitch (ofBatch line19_1258) (ofBatch line19_1261)))))

end SunPack
end

-- SunCheck19Part29
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1264 : batch plan19 1264 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1267 : batch plan19 1267 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1270 : batch plan19 1270 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1273 : batch plan19 1273 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1276 : batch plan19 1276 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1279 : batch plan19 1279 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1282 : batch plan19 1282 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1285 : batch plan19 1285 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1288 : batch plan19 1288 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1291 : batch plan19 1291 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1294 : batch plan19 1294 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1297 : batch plan19 1297 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_29 : RangeOK plan19 1264 1300 :=
  (stitch (stitch (stitch (ofBatch line19_1264) (stitch (ofBatch line19_1267) (ofBatch line19_1270))) (stitch (ofBatch line19_1273) (stitch (ofBatch line19_1276) (ofBatch line19_1279)))) (stitch (stitch (ofBatch line19_1282) (stitch (ofBatch line19_1285) (ofBatch line19_1288))) (stitch (ofBatch line19_1291) (stitch (ofBatch line19_1294) (ofBatch line19_1297)))))

end SunPack
end

-- SunCheck19Part30
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1300 : batch plan19 1300 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1303 : batch plan19 1303 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1306 : batch plan19 1306 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1309 : batch plan19 1309 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1312 : batch plan19 1312 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1315 : batch plan19 1315 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1318 : batch plan19 1318 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1321 : batch plan19 1321 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1324 : batch plan19 1324 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1327 : batch plan19 1327 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1330 : batch plan19 1330 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1333 : batch plan19 1333 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_30 : RangeOK plan19 1300 1336 :=
  (stitch (stitch (stitch (ofBatch line19_1300) (stitch (ofBatch line19_1303) (ofBatch line19_1306))) (stitch (ofBatch line19_1309) (stitch (ofBatch line19_1312) (ofBatch line19_1315)))) (stitch (stitch (ofBatch line19_1318) (stitch (ofBatch line19_1321) (ofBatch line19_1324))) (stitch (ofBatch line19_1327) (stitch (ofBatch line19_1330) (ofBatch line19_1333)))))

end SunPack
end

-- SunCheck19Part31
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1336 : batch plan19 1336 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1339 : batch plan19 1339 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1342 : batch plan19 1342 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1345 : batch plan19 1345 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1348 : batch plan19 1348 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1351 : batch plan19 1351 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1354 : batch plan19 1354 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1357 : batch plan19 1357 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1360 : batch plan19 1360 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1363 : batch plan19 1363 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1366 : batch plan19 1366 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1369 : batch plan19 1369 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_31 : RangeOK plan19 1336 1372 :=
  (stitch (stitch (stitch (ofBatch line19_1336) (stitch (ofBatch line19_1339) (ofBatch line19_1342))) (stitch (ofBatch line19_1345) (stitch (ofBatch line19_1348) (ofBatch line19_1351)))) (stitch (stitch (ofBatch line19_1354) (stitch (ofBatch line19_1357) (ofBatch line19_1360))) (stitch (ofBatch line19_1363) (stitch (ofBatch line19_1366) (ofBatch line19_1369)))))

end SunPack
end

-- SunCheck19Part32
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1372 : batch plan19 1372 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1375 : batch plan19 1375 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1378 : batch plan19 1378 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1381 : batch plan19 1381 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1384 : batch plan19 1384 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1387 : batch plan19 1387 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1390 : batch plan19 1390 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1393 : batch plan19 1393 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1396 : batch plan19 1396 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1399 : batch plan19 1399 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1402 : batch plan19 1402 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1405 : batch plan19 1405 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_32 : RangeOK plan19 1372 1408 :=
  (stitch (stitch (stitch (ofBatch line19_1372) (stitch (ofBatch line19_1375) (ofBatch line19_1378))) (stitch (ofBatch line19_1381) (stitch (ofBatch line19_1384) (ofBatch line19_1387)))) (stitch (stitch (ofBatch line19_1390) (stitch (ofBatch line19_1393) (ofBatch line19_1396))) (stitch (ofBatch line19_1399) (stitch (ofBatch line19_1402) (ofBatch line19_1405)))))

end SunPack
end

-- SunCheck19Part33
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1408 : batch plan19 1408 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1411 : batch plan19 1411 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1414 : batch plan19 1414 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1417 : batch plan19 1417 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1420 : batch plan19 1420 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1423 : batch plan19 1423 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1426 : batch plan19 1426 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1429 : batch plan19 1429 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1432 : batch plan19 1432 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1435 : batch plan19 1435 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1438 : batch plan19 1438 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1441 : batch plan19 1441 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_33 : RangeOK plan19 1408 1444 :=
  (stitch (stitch (stitch (ofBatch line19_1408) (stitch (ofBatch line19_1411) (ofBatch line19_1414))) (stitch (ofBatch line19_1417) (stitch (ofBatch line19_1420) (ofBatch line19_1423)))) (stitch (stitch (ofBatch line19_1426) (stitch (ofBatch line19_1429) (ofBatch line19_1432))) (stitch (ofBatch line19_1435) (stitch (ofBatch line19_1438) (ofBatch line19_1441)))))

end SunPack
end

-- SunCheck19Part34
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1444 : batch plan19 1444 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1447 : batch plan19 1447 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1450 : batch plan19 1450 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1453 : batch plan19 1453 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1456 : batch plan19 1456 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1459 : batch plan19 1459 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1462 : batch plan19 1462 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1465 : batch plan19 1465 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1468 : batch plan19 1468 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1471 : batch plan19 1471 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1474 : batch plan19 1474 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1477 : batch plan19 1477 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_34 : RangeOK plan19 1444 1480 :=
  (stitch (stitch (stitch (ofBatch line19_1444) (stitch (ofBatch line19_1447) (ofBatch line19_1450))) (stitch (ofBatch line19_1453) (stitch (ofBatch line19_1456) (ofBatch line19_1459)))) (stitch (stitch (ofBatch line19_1462) (stitch (ofBatch line19_1465) (ofBatch line19_1468))) (stitch (ofBatch line19_1471) (stitch (ofBatch line19_1474) (ofBatch line19_1477)))))

end SunPack
end

-- SunCheck19Part35
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1480 : batch plan19 1480 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1483 : batch plan19 1483 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1486 : batch plan19 1486 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1489 : batch plan19 1489 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1492 : batch plan19 1492 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1495 : batch plan19 1495 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1498 : batch plan19 1498 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1501 : batch plan19 1501 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1504 : batch plan19 1504 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1507 : batch plan19 1507 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1510 : batch plan19 1510 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1513 : batch plan19 1513 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_35 : RangeOK plan19 1480 1516 :=
  (stitch (stitch (stitch (ofBatch line19_1480) (stitch (ofBatch line19_1483) (ofBatch line19_1486))) (stitch (ofBatch line19_1489) (stitch (ofBatch line19_1492) (ofBatch line19_1495)))) (stitch (stitch (ofBatch line19_1498) (stitch (ofBatch line19_1501) (ofBatch line19_1504))) (stitch (ofBatch line19_1507) (stitch (ofBatch line19_1510) (ofBatch line19_1513)))))

end SunPack
end

-- SunCheck19Part36
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1516 : batch plan19 1516 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1519 : batch plan19 1519 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1522 : batch plan19 1522 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1525 : batch plan19 1525 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1528 : batch plan19 1528 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1531 : batch plan19 1531 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1534 : batch plan19 1534 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1537 : batch plan19 1537 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1540 : batch plan19 1540 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1543 : batch plan19 1543 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1546 : batch plan19 1546 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1549 : batch plan19 1549 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_36 : RangeOK plan19 1516 1552 :=
  (stitch (stitch (stitch (ofBatch line19_1516) (stitch (ofBatch line19_1519) (ofBatch line19_1522))) (stitch (ofBatch line19_1525) (stitch (ofBatch line19_1528) (ofBatch line19_1531)))) (stitch (stitch (ofBatch line19_1534) (stitch (ofBatch line19_1537) (ofBatch line19_1540))) (stitch (ofBatch line19_1543) (stitch (ofBatch line19_1546) (ofBatch line19_1549)))))

end SunPack
end

-- SunCheck19Part37
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1552 : batch plan19 1552 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1555 : batch plan19 1555 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1558 : batch plan19 1558 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1561 : batch plan19 1561 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1564 : batch plan19 1564 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1567 : batch plan19 1567 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1570 : batch plan19 1570 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1573 : batch plan19 1573 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1576 : batch plan19 1576 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1579 : batch plan19 1579 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1582 : batch plan19 1582 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1585 : batch plan19 1585 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_37 : RangeOK plan19 1552 1588 :=
  (stitch (stitch (stitch (ofBatch line19_1552) (stitch (ofBatch line19_1555) (ofBatch line19_1558))) (stitch (ofBatch line19_1561) (stitch (ofBatch line19_1564) (ofBatch line19_1567)))) (stitch (stitch (ofBatch line19_1570) (stitch (ofBatch line19_1573) (ofBatch line19_1576))) (stitch (ofBatch line19_1579) (stitch (ofBatch line19_1582) (ofBatch line19_1585)))))

end SunPack
end

-- SunCheck19Part38
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1588 : batch plan19 1588 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1591 : batch plan19 1591 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1594 : batch plan19 1594 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1597 : batch plan19 1597 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1600 : batch plan19 1600 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1603 : batch plan19 1603 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1606 : batch plan19 1606 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1609 : batch plan19 1609 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1612 : batch plan19 1612 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1615 : batch plan19 1615 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1618 : batch plan19 1618 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1621 : batch plan19 1621 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_38 : RangeOK plan19 1588 1624 :=
  (stitch (stitch (stitch (ofBatch line19_1588) (stitch (ofBatch line19_1591) (ofBatch line19_1594))) (stitch (ofBatch line19_1597) (stitch (ofBatch line19_1600) (ofBatch line19_1603)))) (stitch (stitch (ofBatch line19_1606) (stitch (ofBatch line19_1609) (ofBatch line19_1612))) (stitch (ofBatch line19_1615) (stitch (ofBatch line19_1618) (ofBatch line19_1621)))))

end SunPack
end

-- SunCheck19Part39
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1624 : batch plan19 1624 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1627 : batch plan19 1627 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1630 : batch plan19 1630 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1633 : batch plan19 1633 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1636 : batch plan19 1636 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1639 : batch plan19 1639 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1642 : batch plan19 1642 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1645 : batch plan19 1645 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1648 : batch plan19 1648 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1651 : batch plan19 1651 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1654 : batch plan19 1654 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1657 : batch plan19 1657 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_39 : RangeOK plan19 1624 1660 :=
  (stitch (stitch (stitch (ofBatch line19_1624) (stitch (ofBatch line19_1627) (ofBatch line19_1630))) (stitch (ofBatch line19_1633) (stitch (ofBatch line19_1636) (ofBatch line19_1639)))) (stitch (stitch (ofBatch line19_1642) (stitch (ofBatch line19_1645) (ofBatch line19_1648))) (stitch (ofBatch line19_1651) (stitch (ofBatch line19_1654) (ofBatch line19_1657)))))

end SunPack
end

-- SunCheck19Part40
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1660 : batch plan19 1660 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1663 : batch plan19 1663 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1666 : batch plan19 1666 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1669 : batch plan19 1669 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1672 : batch plan19 1672 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1675 : batch plan19 1675 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1678 : batch plan19 1678 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1681 : batch plan19 1681 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1684 : batch plan19 1684 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1687 : batch plan19 1687 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1690 : batch plan19 1690 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1693 : batch plan19 1693 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_40 : RangeOK plan19 1660 1696 :=
  (stitch (stitch (stitch (ofBatch line19_1660) (stitch (ofBatch line19_1663) (ofBatch line19_1666))) (stitch (ofBatch line19_1669) (stitch (ofBatch line19_1672) (ofBatch line19_1675)))) (stitch (stitch (ofBatch line19_1678) (stitch (ofBatch line19_1681) (ofBatch line19_1684))) (stitch (ofBatch line19_1687) (stitch (ofBatch line19_1690) (ofBatch line19_1693)))))

end SunPack
end

-- SunCheck19Part41
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1696 : batch plan19 1696 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1699 : batch plan19 1699 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1702 : batch plan19 1702 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1705 : batch plan19 1705 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1708 : batch plan19 1708 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1711 : batch plan19 1711 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1714 : batch plan19 1714 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1717 : batch plan19 1717 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1720 : batch plan19 1720 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1723 : batch plan19 1723 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1726 : batch plan19 1726 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1729 : batch plan19 1729 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_41 : RangeOK plan19 1696 1732 :=
  (stitch (stitch (stitch (ofBatch line19_1696) (stitch (ofBatch line19_1699) (ofBatch line19_1702))) (stitch (ofBatch line19_1705) (stitch (ofBatch line19_1708) (ofBatch line19_1711)))) (stitch (stitch (ofBatch line19_1714) (stitch (ofBatch line19_1717) (ofBatch line19_1720))) (stitch (ofBatch line19_1723) (stitch (ofBatch line19_1726) (ofBatch line19_1729)))))

end SunPack
end

-- SunCheck19Part42
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1732 : batch plan19 1732 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1735 : batch plan19 1735 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1738 : batch plan19 1738 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1741 : batch plan19 1741 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1744 : batch plan19 1744 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1747 : batch plan19 1747 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1750 : batch plan19 1750 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1753 : batch plan19 1753 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1756 : batch plan19 1756 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1759 : batch plan19 1759 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1762 : batch plan19 1762 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1765 : batch plan19 1765 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_42 : RangeOK plan19 1732 1768 :=
  (stitch (stitch (stitch (ofBatch line19_1732) (stitch (ofBatch line19_1735) (ofBatch line19_1738))) (stitch (ofBatch line19_1741) (stitch (ofBatch line19_1744) (ofBatch line19_1747)))) (stitch (stitch (ofBatch line19_1750) (stitch (ofBatch line19_1753) (ofBatch line19_1756))) (stitch (ofBatch line19_1759) (stitch (ofBatch line19_1762) (ofBatch line19_1765)))))

end SunPack
end

-- SunCheck19Part43
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1768 : batch plan19 1768 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1771 : batch plan19 1771 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1774 : batch plan19 1774 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1777 : batch plan19 1777 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1780 : batch plan19 1780 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1783 : batch plan19 1783 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1786 : batch plan19 1786 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1789 : batch plan19 1789 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1792 : batch plan19 1792 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1795 : batch plan19 1795 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1798 : batch plan19 1798 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1801 : batch plan19 1801 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_43 : RangeOK plan19 1768 1804 :=
  (stitch (stitch (stitch (ofBatch line19_1768) (stitch (ofBatch line19_1771) (ofBatch line19_1774))) (stitch (ofBatch line19_1777) (stitch (ofBatch line19_1780) (ofBatch line19_1783)))) (stitch (stitch (ofBatch line19_1786) (stitch (ofBatch line19_1789) (ofBatch line19_1792))) (stitch (ofBatch line19_1795) (stitch (ofBatch line19_1798) (ofBatch line19_1801)))))

end SunPack
end

open SunPack
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2_H1_R1.H1 := by
  have checked : RangeOK plan19 256 1804 := (stitch (stitch (stitch (stitch (stitch check19_1 check19_2) (stitch check19_3 (stitch check19_4 check19_5))) (stitch (stitch check19_6 check19_7) (stitch check19_8 (stitch check19_9 check19_10)))) (stitch (stitch (stitch check19_11 check19_12) (stitch check19_13 (stitch check19_14 check19_15))) (stitch (stitch check19_16 (stitch check19_17 check19_18)) (stitch check19_19 (stitch check19_20 check19_21))))) (stitch (stitch (stitch (stitch check19_22 check19_23) (stitch check19_24 (stitch check19_25 check19_26))) (stitch (stitch check19_27 (stitch check19_28 check19_29)) (stitch check19_30 (stitch check19_31 check19_32)))) (stitch (stitch (stitch check19_33 check19_34) (stitch check19_35 (stitch check19_36 check19_37))) (stitch (stitch check19_38 (stitch check19_39 check19_40)) (stitch check19_41 (stitch check19_42 check19_43))))))
  intro D a b hl hh pos low top wide alo ahi blo bhi size cost h hn hp
  let t := (((a+b)/2 : ℕ) + h).toNat
  have ok := checked (a+b) hl hh
  obtain ⟨u,x,v,y,hu,hx,hv,hy,hm,he⟩ :=
    rowSound (a := a) (b := b) (t := t) good19 ok low top pos cost alo ahi blo bhi
      rfl (by unfold t; omega) (by unfold t; omega) (by unfold t; omega)
  refine ⟨u,x,v,y,hu,hx,hv,hy,hm,?_⟩
  rw [Nat.mul_add D a b] at he
  unfold t at he
  omega
