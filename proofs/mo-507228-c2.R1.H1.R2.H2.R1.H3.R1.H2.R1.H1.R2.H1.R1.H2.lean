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

-- SunCheck19Part44
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1804 : batch plan19 1804 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1807 : batch plan19 1807 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1810 : batch plan19 1810 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1813 : batch plan19 1813 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1816 : batch plan19 1816 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1819 : batch plan19 1819 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1822 : batch plan19 1822 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1825 : batch plan19 1825 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1828 : batch plan19 1828 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1831 : batch plan19 1831 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1834 : batch plan19 1834 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1837 : batch plan19 1837 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_44 : RangeOK plan19 1804 1840 :=
  (stitch (stitch (stitch (ofBatch line19_1804) (stitch (ofBatch line19_1807) (ofBatch line19_1810))) (stitch (ofBatch line19_1813) (stitch (ofBatch line19_1816) (ofBatch line19_1819)))) (stitch (stitch (ofBatch line19_1822) (stitch (ofBatch line19_1825) (ofBatch line19_1828))) (stitch (ofBatch line19_1831) (stitch (ofBatch line19_1834) (ofBatch line19_1837)))))

end SunPack
end

-- SunCheck19Part45
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1840 : batch plan19 1840 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1843 : batch plan19 1843 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1846 : batch plan19 1846 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1849 : batch plan19 1849 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1852 : batch plan19 1852 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1855 : batch plan19 1855 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1858 : batch plan19 1858 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1861 : batch plan19 1861 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1864 : batch plan19 1864 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1867 : batch plan19 1867 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1870 : batch plan19 1870 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1873 : batch plan19 1873 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_45 : RangeOK plan19 1840 1876 :=
  (stitch (stitch (stitch (ofBatch line19_1840) (stitch (ofBatch line19_1843) (ofBatch line19_1846))) (stitch (ofBatch line19_1849) (stitch (ofBatch line19_1852) (ofBatch line19_1855)))) (stitch (stitch (ofBatch line19_1858) (stitch (ofBatch line19_1861) (ofBatch line19_1864))) (stitch (ofBatch line19_1867) (stitch (ofBatch line19_1870) (ofBatch line19_1873)))))

end SunPack
end

-- SunCheck19Part46
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1876 : batch plan19 1876 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1879 : batch plan19 1879 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1882 : batch plan19 1882 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1885 : batch plan19 1885 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1888 : batch plan19 1888 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1891 : batch plan19 1891 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1894 : batch plan19 1894 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1897 : batch plan19 1897 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1900 : batch plan19 1900 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1903 : batch plan19 1903 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1906 : batch plan19 1906 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1909 : batch plan19 1909 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_46 : RangeOK plan19 1876 1912 :=
  (stitch (stitch (stitch (ofBatch line19_1876) (stitch (ofBatch line19_1879) (ofBatch line19_1882))) (stitch (ofBatch line19_1885) (stitch (ofBatch line19_1888) (ofBatch line19_1891)))) (stitch (stitch (ofBatch line19_1894) (stitch (ofBatch line19_1897) (ofBatch line19_1900))) (stitch (ofBatch line19_1903) (stitch (ofBatch line19_1906) (ofBatch line19_1909)))))

end SunPack
end

-- SunCheck19Part47
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1912 : batch plan19 1912 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1915 : batch plan19 1915 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1918 : batch plan19 1918 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1921 : batch plan19 1921 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1924 : batch plan19 1924 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1927 : batch plan19 1927 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1930 : batch plan19 1930 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1933 : batch plan19 1933 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1936 : batch plan19 1936 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1939 : batch plan19 1939 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1942 : batch plan19 1942 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1945 : batch plan19 1945 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_47 : RangeOK plan19 1912 1948 :=
  (stitch (stitch (stitch (ofBatch line19_1912) (stitch (ofBatch line19_1915) (ofBatch line19_1918))) (stitch (ofBatch line19_1921) (stitch (ofBatch line19_1924) (ofBatch line19_1927)))) (stitch (stitch (ofBatch line19_1930) (stitch (ofBatch line19_1933) (ofBatch line19_1936))) (stitch (ofBatch line19_1939) (stitch (ofBatch line19_1942) (ofBatch line19_1945)))))

end SunPack
end

-- SunCheck19Part48
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1948 : batch plan19 1948 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1951 : batch plan19 1951 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1954 : batch plan19 1954 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1957 : batch plan19 1957 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1960 : batch plan19 1960 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1963 : batch plan19 1963 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1966 : batch plan19 1966 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1969 : batch plan19 1969 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1972 : batch plan19 1972 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1975 : batch plan19 1975 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1978 : batch plan19 1978 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1981 : batch plan19 1981 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_48 : RangeOK plan19 1948 1984 :=
  (stitch (stitch (stitch (ofBatch line19_1948) (stitch (ofBatch line19_1951) (ofBatch line19_1954))) (stitch (ofBatch line19_1957) (stitch (ofBatch line19_1960) (ofBatch line19_1963)))) (stitch (stitch (ofBatch line19_1966) (stitch (ofBatch line19_1969) (ofBatch line19_1972))) (stitch (ofBatch line19_1975) (stitch (ofBatch line19_1978) (ofBatch line19_1981)))))

end SunPack
end

-- SunCheck19Part49
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1984 : batch plan19 1984 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1987 : batch plan19 1987 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1990 : batch plan19 1990 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1993 : batch plan19 1993 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1996 : batch plan19 1996 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_1999 : batch plan19 1999 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2002 : batch plan19 2002 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2005 : batch plan19 2005 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2008 : batch plan19 2008 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2011 : batch plan19 2011 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2014 : batch plan19 2014 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2017 : batch plan19 2017 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_49 : RangeOK plan19 1984 2020 :=
  (stitch (stitch (stitch (ofBatch line19_1984) (stitch (ofBatch line19_1987) (ofBatch line19_1990))) (stitch (ofBatch line19_1993) (stitch (ofBatch line19_1996) (ofBatch line19_1999)))) (stitch (stitch (ofBatch line19_2002) (stitch (ofBatch line19_2005) (ofBatch line19_2008))) (stitch (ofBatch line19_2011) (stitch (ofBatch line19_2014) (ofBatch line19_2017)))))

end SunPack
end

-- SunCheck19Part50
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2020 : batch plan19 2020 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2023 : batch plan19 2023 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2026 : batch plan19 2026 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2029 : batch plan19 2029 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2032 : batch plan19 2032 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2035 : batch plan19 2035 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2038 : batch plan19 2038 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2041 : batch plan19 2041 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2044 : batch plan19 2044 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2047 : batch plan19 2047 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2050 : batch plan19 2050 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2053 : batch plan19 2053 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_50 : RangeOK plan19 2020 2056 :=
  (stitch (stitch (stitch (ofBatch line19_2020) (stitch (ofBatch line19_2023) (ofBatch line19_2026))) (stitch (ofBatch line19_2029) (stitch (ofBatch line19_2032) (ofBatch line19_2035)))) (stitch (stitch (ofBatch line19_2038) (stitch (ofBatch line19_2041) (ofBatch line19_2044))) (stitch (ofBatch line19_2047) (stitch (ofBatch line19_2050) (ofBatch line19_2053)))))

end SunPack
end

-- SunCheck19Part51
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2056 : batch plan19 2056 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2059 : batch plan19 2059 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2062 : batch plan19 2062 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2065 : batch plan19 2065 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2068 : batch plan19 2068 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2071 : batch plan19 2071 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2074 : batch plan19 2074 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2077 : batch plan19 2077 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2080 : batch plan19 2080 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2083 : batch plan19 2083 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2086 : batch plan19 2086 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2089 : batch plan19 2089 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_51 : RangeOK plan19 2056 2092 :=
  (stitch (stitch (stitch (ofBatch line19_2056) (stitch (ofBatch line19_2059) (ofBatch line19_2062))) (stitch (ofBatch line19_2065) (stitch (ofBatch line19_2068) (ofBatch line19_2071)))) (stitch (stitch (ofBatch line19_2074) (stitch (ofBatch line19_2077) (ofBatch line19_2080))) (stitch (ofBatch line19_2083) (stitch (ofBatch line19_2086) (ofBatch line19_2089)))))

end SunPack
end

-- SunCheck19Part52
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2092 : batch plan19 2092 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2095 : batch plan19 2095 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2098 : batch plan19 2098 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2101 : batch plan19 2101 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2104 : batch plan19 2104 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2107 : batch plan19 2107 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2110 : batch plan19 2110 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2113 : batch plan19 2113 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2116 : batch plan19 2116 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2119 : batch plan19 2119 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2122 : batch plan19 2122 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2125 : batch plan19 2125 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_52 : RangeOK plan19 2092 2128 :=
  (stitch (stitch (stitch (ofBatch line19_2092) (stitch (ofBatch line19_2095) (ofBatch line19_2098))) (stitch (ofBatch line19_2101) (stitch (ofBatch line19_2104) (ofBatch line19_2107)))) (stitch (stitch (ofBatch line19_2110) (stitch (ofBatch line19_2113) (ofBatch line19_2116))) (stitch (ofBatch line19_2119) (stitch (ofBatch line19_2122) (ofBatch line19_2125)))))

end SunPack
end

-- SunCheck19Part53
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2128 : batch plan19 2128 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2131 : batch plan19 2131 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2134 : batch plan19 2134 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2137 : batch plan19 2137 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2140 : batch plan19 2140 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2143 : batch plan19 2143 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2146 : batch plan19 2146 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2149 : batch plan19 2149 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2152 : batch plan19 2152 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2155 : batch plan19 2155 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2158 : batch plan19 2158 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2161 : batch plan19 2161 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_53 : RangeOK plan19 2128 2164 :=
  (stitch (stitch (stitch (ofBatch line19_2128) (stitch (ofBatch line19_2131) (ofBatch line19_2134))) (stitch (ofBatch line19_2137) (stitch (ofBatch line19_2140) (ofBatch line19_2143)))) (stitch (stitch (ofBatch line19_2146) (stitch (ofBatch line19_2149) (ofBatch line19_2152))) (stitch (ofBatch line19_2155) (stitch (ofBatch line19_2158) (ofBatch line19_2161)))))

end SunPack
end

-- SunCheck19Part54
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2164 : batch plan19 2164 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2167 : batch plan19 2167 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2170 : batch plan19 2170 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2173 : batch plan19 2173 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2176 : batch plan19 2176 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2179 : batch plan19 2179 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2182 : batch plan19 2182 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2185 : batch plan19 2185 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2188 : batch plan19 2188 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2191 : batch plan19 2191 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2194 : batch plan19 2194 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2197 : batch plan19 2197 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_54 : RangeOK plan19 2164 2200 :=
  (stitch (stitch (stitch (ofBatch line19_2164) (stitch (ofBatch line19_2167) (ofBatch line19_2170))) (stitch (ofBatch line19_2173) (stitch (ofBatch line19_2176) (ofBatch line19_2179)))) (stitch (stitch (ofBatch line19_2182) (stitch (ofBatch line19_2185) (ofBatch line19_2188))) (stitch (ofBatch line19_2191) (stitch (ofBatch line19_2194) (ofBatch line19_2197)))))

end SunPack
end

-- SunCheck19Part55
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2200 : batch plan19 2200 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2203 : batch plan19 2203 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2206 : batch plan19 2206 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2209 : batch plan19 2209 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2212 : batch plan19 2212 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2215 : batch plan19 2215 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2218 : batch plan19 2218 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2221 : batch plan19 2221 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2224 : batch plan19 2224 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2227 : batch plan19 2227 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2230 : batch plan19 2230 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2233 : batch plan19 2233 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_55 : RangeOK plan19 2200 2236 :=
  (stitch (stitch (stitch (ofBatch line19_2200) (stitch (ofBatch line19_2203) (ofBatch line19_2206))) (stitch (ofBatch line19_2209) (stitch (ofBatch line19_2212) (ofBatch line19_2215)))) (stitch (stitch (ofBatch line19_2218) (stitch (ofBatch line19_2221) (ofBatch line19_2224))) (stitch (ofBatch line19_2227) (stitch (ofBatch line19_2230) (ofBatch line19_2233)))))

end SunPack
end

-- SunCheck19Part56
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2236 : batch plan19 2236 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2239 : batch plan19 2239 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2242 : batch plan19 2242 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2245 : batch plan19 2245 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2248 : batch plan19 2248 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2251 : batch plan19 2251 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2254 : batch plan19 2254 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2257 : batch plan19 2257 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2260 : batch plan19 2260 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2263 : batch plan19 2263 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2266 : batch plan19 2266 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2269 : batch plan19 2269 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_56 : RangeOK plan19 2236 2272 :=
  (stitch (stitch (stitch (ofBatch line19_2236) (stitch (ofBatch line19_2239) (ofBatch line19_2242))) (stitch (ofBatch line19_2245) (stitch (ofBatch line19_2248) (ofBatch line19_2251)))) (stitch (stitch (ofBatch line19_2254) (stitch (ofBatch line19_2257) (ofBatch line19_2260))) (stitch (ofBatch line19_2263) (stitch (ofBatch line19_2266) (ofBatch line19_2269)))))

end SunPack
end

-- SunCheck19Part57
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2272 : batch plan19 2272 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2275 : batch plan19 2275 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2278 : batch plan19 2278 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2281 : batch plan19 2281 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2284 : batch plan19 2284 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2287 : batch plan19 2287 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2290 : batch plan19 2290 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2293 : batch plan19 2293 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2296 : batch plan19 2296 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2299 : batch plan19 2299 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2302 : batch plan19 2302 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2305 : batch plan19 2305 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_57 : RangeOK plan19 2272 2308 :=
  (stitch (stitch (stitch (ofBatch line19_2272) (stitch (ofBatch line19_2275) (ofBatch line19_2278))) (stitch (ofBatch line19_2281) (stitch (ofBatch line19_2284) (ofBatch line19_2287)))) (stitch (stitch (ofBatch line19_2290) (stitch (ofBatch line19_2293) (ofBatch line19_2296))) (stitch (ofBatch line19_2299) (stitch (ofBatch line19_2302) (ofBatch line19_2305)))))

end SunPack
end

-- SunCheck19Part58
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2308 : batch plan19 2308 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2311 : batch plan19 2311 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2314 : batch plan19 2314 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2317 : batch plan19 2317 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2320 : batch plan19 2320 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2323 : batch plan19 2323 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2326 : batch plan19 2326 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2329 : batch plan19 2329 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2332 : batch plan19 2332 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2335 : batch plan19 2335 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2338 : batch plan19 2338 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2341 : batch plan19 2341 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_58 : RangeOK plan19 2308 2344 :=
  (stitch (stitch (stitch (ofBatch line19_2308) (stitch (ofBatch line19_2311) (ofBatch line19_2314))) (stitch (ofBatch line19_2317) (stitch (ofBatch line19_2320) (ofBatch line19_2323)))) (stitch (stitch (ofBatch line19_2326) (stitch (ofBatch line19_2329) (ofBatch line19_2332))) (stitch (ofBatch line19_2335) (stitch (ofBatch line19_2338) (ofBatch line19_2341)))))

end SunPack
end

-- SunCheck19Part59
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2344 : batch plan19 2344 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2347 : batch plan19 2347 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2350 : batch plan19 2350 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2353 : batch plan19 2353 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2356 : batch plan19 2356 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2359 : batch plan19 2359 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2362 : batch plan19 2362 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2365 : batch plan19 2365 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2368 : batch plan19 2368 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2371 : batch plan19 2371 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2374 : batch plan19 2374 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2377 : batch plan19 2377 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_59 : RangeOK plan19 2344 2380 :=
  (stitch (stitch (stitch (ofBatch line19_2344) (stitch (ofBatch line19_2347) (ofBatch line19_2350))) (stitch (ofBatch line19_2353) (stitch (ofBatch line19_2356) (ofBatch line19_2359)))) (stitch (stitch (ofBatch line19_2362) (stitch (ofBatch line19_2365) (ofBatch line19_2368))) (stitch (ofBatch line19_2371) (stitch (ofBatch line19_2374) (ofBatch line19_2377)))))

end SunPack
end

-- SunCheck19Part60
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2380 : batch plan19 2380 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2383 : batch plan19 2383 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2386 : batch plan19 2386 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2389 : batch plan19 2389 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2392 : batch plan19 2392 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2395 : batch plan19 2395 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2398 : batch plan19 2398 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2401 : batch plan19 2401 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2404 : batch plan19 2404 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2407 : batch plan19 2407 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2410 : batch plan19 2410 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2413 : batch plan19 2413 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_60 : RangeOK plan19 2380 2416 :=
  (stitch (stitch (stitch (ofBatch line19_2380) (stitch (ofBatch line19_2383) (ofBatch line19_2386))) (stitch (ofBatch line19_2389) (stitch (ofBatch line19_2392) (ofBatch line19_2395)))) (stitch (stitch (ofBatch line19_2398) (stitch (ofBatch line19_2401) (ofBatch line19_2404))) (stitch (ofBatch line19_2407) (stitch (ofBatch line19_2410) (ofBatch line19_2413)))))

end SunPack
end

-- SunCheck19Part61
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2416 : batch plan19 2416 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2419 : batch plan19 2419 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2422 : batch plan19 2422 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2425 : batch plan19 2425 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2428 : batch plan19 2428 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2431 : batch plan19 2431 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2434 : batch plan19 2434 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2437 : batch plan19 2437 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2440 : batch plan19 2440 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2443 : batch plan19 2443 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2446 : batch plan19 2446 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2449 : batch plan19 2449 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_61 : RangeOK plan19 2416 2452 :=
  (stitch (stitch (stitch (ofBatch line19_2416) (stitch (ofBatch line19_2419) (ofBatch line19_2422))) (stitch (ofBatch line19_2425) (stitch (ofBatch line19_2428) (ofBatch line19_2431)))) (stitch (stitch (ofBatch line19_2434) (stitch (ofBatch line19_2437) (ofBatch line19_2440))) (stitch (ofBatch line19_2443) (stitch (ofBatch line19_2446) (ofBatch line19_2449)))))

end SunPack
end

-- SunCheck19Part62
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2452 : batch plan19 2452 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2455 : batch plan19 2455 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2458 : batch plan19 2458 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2461 : batch plan19 2461 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2464 : batch plan19 2464 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2467 : batch plan19 2467 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2470 : batch plan19 2470 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2473 : batch plan19 2473 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2476 : batch plan19 2476 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2479 : batch plan19 2479 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2482 : batch plan19 2482 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2485 : batch plan19 2485 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_62 : RangeOK plan19 2452 2488 :=
  (stitch (stitch (stitch (ofBatch line19_2452) (stitch (ofBatch line19_2455) (ofBatch line19_2458))) (stitch (ofBatch line19_2461) (stitch (ofBatch line19_2464) (ofBatch line19_2467)))) (stitch (stitch (ofBatch line19_2470) (stitch (ofBatch line19_2473) (ofBatch line19_2476))) (stitch (ofBatch line19_2479) (stitch (ofBatch line19_2482) (ofBatch line19_2485)))))

end SunPack
end

-- SunCheck19Part63
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2488 : batch plan19 2488 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2491 : batch plan19 2491 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2494 : batch plan19 2494 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2497 : batch plan19 2497 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2500 : batch plan19 2500 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2503 : batch plan19 2503 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2506 : batch plan19 2506 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2509 : batch plan19 2509 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2512 : batch plan19 2512 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2515 : batch plan19 2515 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2518 : batch plan19 2518 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2521 : batch plan19 2521 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_63 : RangeOK plan19 2488 2524 :=
  (stitch (stitch (stitch (ofBatch line19_2488) (stitch (ofBatch line19_2491) (ofBatch line19_2494))) (stitch (ofBatch line19_2497) (stitch (ofBatch line19_2500) (ofBatch line19_2503)))) (stitch (stitch (ofBatch line19_2506) (stitch (ofBatch line19_2509) (ofBatch line19_2512))) (stitch (ofBatch line19_2515) (stitch (ofBatch line19_2518) (ofBatch line19_2521)))))

end SunPack
end

-- SunCheck19Part64
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2524 : batch plan19 2524 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2527 : batch plan19 2527 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2530 : batch plan19 2530 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2533 : batch plan19 2533 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2536 : batch plan19 2536 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2539 : batch plan19 2539 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2542 : batch plan19 2542 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2545 : batch plan19 2545 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2548 : batch plan19 2548 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2551 : batch plan19 2551 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2554 : batch plan19 2554 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2557 : batch plan19 2557 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_64 : RangeOK plan19 2524 2560 :=
  (stitch (stitch (stitch (ofBatch line19_2524) (stitch (ofBatch line19_2527) (ofBatch line19_2530))) (stitch (ofBatch line19_2533) (stitch (ofBatch line19_2536) (ofBatch line19_2539)))) (stitch (stitch (ofBatch line19_2542) (stitch (ofBatch line19_2545) (ofBatch line19_2548))) (stitch (ofBatch line19_2551) (stitch (ofBatch line19_2554) (ofBatch line19_2557)))))

end SunPack
end

-- SunCheck19Part65
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2560 : batch plan19 2560 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2563 : batch plan19 2563 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2566 : batch plan19 2566 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2569 : batch plan19 2569 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2572 : batch plan19 2572 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2575 : batch plan19 2575 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2578 : batch plan19 2578 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2581 : batch plan19 2581 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2584 : batch plan19 2584 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2587 : batch plan19 2587 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2590 : batch plan19 2590 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2593 : batch plan19 2593 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_65 : RangeOK plan19 2560 2596 :=
  (stitch (stitch (stitch (ofBatch line19_2560) (stitch (ofBatch line19_2563) (ofBatch line19_2566))) (stitch (ofBatch line19_2569) (stitch (ofBatch line19_2572) (ofBatch line19_2575)))) (stitch (stitch (ofBatch line19_2578) (stitch (ofBatch line19_2581) (ofBatch line19_2584))) (stitch (ofBatch line19_2587) (stitch (ofBatch line19_2590) (ofBatch line19_2593)))))

end SunPack
end

-- SunCheck19Part66
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2596 : batch plan19 2596 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2599 : batch plan19 2599 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2602 : batch plan19 2602 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2605 : batch plan19 2605 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2608 : batch plan19 2608 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2611 : batch plan19 2611 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2614 : batch plan19 2614 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2617 : batch plan19 2617 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2620 : batch plan19 2620 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2623 : batch plan19 2623 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2626 : batch plan19 2626 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2629 : batch plan19 2629 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_66 : RangeOK plan19 2596 2632 :=
  (stitch (stitch (stitch (ofBatch line19_2596) (stitch (ofBatch line19_2599) (ofBatch line19_2602))) (stitch (ofBatch line19_2605) (stitch (ofBatch line19_2608) (ofBatch line19_2611)))) (stitch (stitch (ofBatch line19_2614) (stitch (ofBatch line19_2617) (ofBatch line19_2620))) (stitch (ofBatch line19_2623) (stitch (ofBatch line19_2626) (ofBatch line19_2629)))))

end SunPack
end

-- SunCheck19Part67
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2632 : batch plan19 2632 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2635 : batch plan19 2635 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2638 : batch plan19 2638 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2641 : batch plan19 2641 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2644 : batch plan19 2644 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2647 : batch plan19 2647 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2650 : batch plan19 2650 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2653 : batch plan19 2653 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2656 : batch plan19 2656 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2659 : batch plan19 2659 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2662 : batch plan19 2662 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2665 : batch plan19 2665 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_67 : RangeOK plan19 2632 2668 :=
  (stitch (stitch (stitch (ofBatch line19_2632) (stitch (ofBatch line19_2635) (ofBatch line19_2638))) (stitch (ofBatch line19_2641) (stitch (ofBatch line19_2644) (ofBatch line19_2647)))) (stitch (stitch (ofBatch line19_2650) (stitch (ofBatch line19_2653) (ofBatch line19_2656))) (stitch (ofBatch line19_2659) (stitch (ofBatch line19_2662) (ofBatch line19_2665)))))

end SunPack
end

-- SunCheck19Part68
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2668 : batch plan19 2668 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2671 : batch plan19 2671 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2674 : batch plan19 2674 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2677 : batch plan19 2677 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2680 : batch plan19 2680 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2683 : batch plan19 2683 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2686 : batch plan19 2686 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2689 : batch plan19 2689 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2692 : batch plan19 2692 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2695 : batch plan19 2695 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2698 : batch plan19 2698 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2701 : batch plan19 2701 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_68 : RangeOK plan19 2668 2704 :=
  (stitch (stitch (stitch (ofBatch line19_2668) (stitch (ofBatch line19_2671) (ofBatch line19_2674))) (stitch (ofBatch line19_2677) (stitch (ofBatch line19_2680) (ofBatch line19_2683)))) (stitch (stitch (ofBatch line19_2686) (stitch (ofBatch line19_2689) (ofBatch line19_2692))) (stitch (ofBatch line19_2695) (stitch (ofBatch line19_2698) (ofBatch line19_2701)))))

end SunPack
end

-- SunCheck19Part69
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2704 : batch plan19 2704 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2707 : batch plan19 2707 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2710 : batch plan19 2710 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2713 : batch plan19 2713 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2716 : batch plan19 2716 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2719 : batch plan19 2719 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2722 : batch plan19 2722 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2725 : batch plan19 2725 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2728 : batch plan19 2728 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2731 : batch plan19 2731 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2734 : batch plan19 2734 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2737 : batch plan19 2737 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_69 : RangeOK plan19 2704 2740 :=
  (stitch (stitch (stitch (ofBatch line19_2704) (stitch (ofBatch line19_2707) (ofBatch line19_2710))) (stitch (ofBatch line19_2713) (stitch (ofBatch line19_2716) (ofBatch line19_2719)))) (stitch (stitch (ofBatch line19_2722) (stitch (ofBatch line19_2725) (ofBatch line19_2728))) (stitch (ofBatch line19_2731) (stitch (ofBatch line19_2734) (ofBatch line19_2737)))))

end SunPack
end

-- SunCheck19Part70
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2740 : batch plan19 2740 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2743 : batch plan19 2743 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2746 : batch plan19 2746 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2749 : batch plan19 2749 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2752 : batch plan19 2752 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2755 : batch plan19 2755 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2758 : batch plan19 2758 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2761 : batch plan19 2761 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2764 : batch plan19 2764 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2767 : batch plan19 2767 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2770 : batch plan19 2770 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2773 : batch plan19 2773 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_70 : RangeOK plan19 2740 2776 :=
  (stitch (stitch (stitch (ofBatch line19_2740) (stitch (ofBatch line19_2743) (ofBatch line19_2746))) (stitch (ofBatch line19_2749) (stitch (ofBatch line19_2752) (ofBatch line19_2755)))) (stitch (stitch (ofBatch line19_2758) (stitch (ofBatch line19_2761) (ofBatch line19_2764))) (stitch (ofBatch line19_2767) (stitch (ofBatch line19_2770) (ofBatch line19_2773)))))

end SunPack
end

-- SunCheck19Part71
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2776 : batch plan19 2776 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2779 : batch plan19 2779 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2782 : batch plan19 2782 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2785 : batch plan19 2785 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2788 : batch plan19 2788 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2791 : batch plan19 2791 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2794 : batch plan19 2794 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2797 : batch plan19 2797 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2800 : batch plan19 2800 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2803 : batch plan19 2803 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2806 : batch plan19 2806 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2809 : batch plan19 2809 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_71 : RangeOK plan19 2776 2812 :=
  (stitch (stitch (stitch (ofBatch line19_2776) (stitch (ofBatch line19_2779) (ofBatch line19_2782))) (stitch (ofBatch line19_2785) (stitch (ofBatch line19_2788) (ofBatch line19_2791)))) (stitch (stitch (ofBatch line19_2794) (stitch (ofBatch line19_2797) (ofBatch line19_2800))) (stitch (ofBatch line19_2803) (stitch (ofBatch line19_2806) (ofBatch line19_2809)))))

end SunPack
end

-- SunCheck19Part72
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2812 : batch plan19 2812 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2815 : batch plan19 2815 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2818 : batch plan19 2818 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2821 : batch plan19 2821 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2824 : batch plan19 2824 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2827 : batch plan19 2827 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2830 : batch plan19 2830 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2833 : batch plan19 2833 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2836 : batch plan19 2836 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2839 : batch plan19 2839 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2842 : batch plan19 2842 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2845 : batch plan19 2845 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_72 : RangeOK plan19 2812 2848 :=
  (stitch (stitch (stitch (ofBatch line19_2812) (stitch (ofBatch line19_2815) (ofBatch line19_2818))) (stitch (ofBatch line19_2821) (stitch (ofBatch line19_2824) (ofBatch line19_2827)))) (stitch (stitch (ofBatch line19_2830) (stitch (ofBatch line19_2833) (ofBatch line19_2836))) (stitch (ofBatch line19_2839) (stitch (ofBatch line19_2842) (ofBatch line19_2845)))))

end SunPack
end

-- SunCheck19Part73
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2848 : batch plan19 2848 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2851 : batch plan19 2851 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2854 : batch plan19 2854 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2857 : batch plan19 2857 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2860 : batch plan19 2860 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2863 : batch plan19 2863 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2866 : batch plan19 2866 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2869 : batch plan19 2869 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2872 : batch plan19 2872 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2875 : batch plan19 2875 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2878 : batch plan19 2878 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2881 : batch plan19 2881 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_73 : RangeOK plan19 2848 2884 :=
  (stitch (stitch (stitch (ofBatch line19_2848) (stitch (ofBatch line19_2851) (ofBatch line19_2854))) (stitch (ofBatch line19_2857) (stitch (ofBatch line19_2860) (ofBatch line19_2863)))) (stitch (stitch (ofBatch line19_2866) (stitch (ofBatch line19_2869) (ofBatch line19_2872))) (stitch (ofBatch line19_2875) (stitch (ofBatch line19_2878) (ofBatch line19_2881)))))

end SunPack
end

-- SunCheck19Part74
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2884 : batch plan19 2884 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2887 : batch plan19 2887 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2890 : batch plan19 2890 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2893 : batch plan19 2893 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2896 : batch plan19 2896 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2899 : batch plan19 2899 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2902 : batch plan19 2902 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2905 : batch plan19 2905 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2908 : batch plan19 2908 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2911 : batch plan19 2911 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2914 : batch plan19 2914 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2917 : batch plan19 2917 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_74 : RangeOK plan19 2884 2920 :=
  (stitch (stitch (stitch (ofBatch line19_2884) (stitch (ofBatch line19_2887) (ofBatch line19_2890))) (stitch (ofBatch line19_2893) (stitch (ofBatch line19_2896) (ofBatch line19_2899)))) (stitch (stitch (ofBatch line19_2902) (stitch (ofBatch line19_2905) (ofBatch line19_2908))) (stitch (ofBatch line19_2911) (stitch (ofBatch line19_2914) (ofBatch line19_2917)))))

end SunPack
end

-- SunCheck19Part75
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2920 : batch plan19 2920 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2923 : batch plan19 2923 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2926 : batch plan19 2926 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2929 : batch plan19 2929 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2932 : batch plan19 2932 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2935 : batch plan19 2935 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2938 : batch plan19 2938 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2941 : batch plan19 2941 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2944 : batch plan19 2944 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2947 : batch plan19 2947 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2950 : batch plan19 2950 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2953 : batch plan19 2953 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_75 : RangeOK plan19 2920 2956 :=
  (stitch (stitch (stitch (ofBatch line19_2920) (stitch (ofBatch line19_2923) (ofBatch line19_2926))) (stitch (ofBatch line19_2929) (stitch (ofBatch line19_2932) (ofBatch line19_2935)))) (stitch (stitch (ofBatch line19_2938) (stitch (ofBatch line19_2941) (ofBatch line19_2944))) (stitch (ofBatch line19_2947) (stitch (ofBatch line19_2950) (ofBatch line19_2953)))))

end SunPack
end

-- SunCheck19Part76
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2956 : batch plan19 2956 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2959 : batch plan19 2959 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2962 : batch plan19 2962 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2965 : batch plan19 2965 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2968 : batch plan19 2968 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2971 : batch plan19 2971 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2974 : batch plan19 2974 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2977 : batch plan19 2977 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2980 : batch plan19 2980 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2983 : batch plan19 2983 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2986 : batch plan19 2986 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2989 : batch plan19 2989 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_76 : RangeOK plan19 2956 2992 :=
  (stitch (stitch (stitch (ofBatch line19_2956) (stitch (ofBatch line19_2959) (ofBatch line19_2962))) (stitch (ofBatch line19_2965) (stitch (ofBatch line19_2968) (ofBatch line19_2971)))) (stitch (stitch (ofBatch line19_2974) (stitch (ofBatch line19_2977) (ofBatch line19_2980))) (stitch (ofBatch line19_2983) (stitch (ofBatch line19_2986) (ofBatch line19_2989)))))

end SunPack
end

-- SunCheck19Part77
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2992 : batch plan19 2992 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2995 : batch plan19 2995 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_2998 : batch plan19 2998 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3001 : batch plan19 3001 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3004 : batch plan19 3004 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3007 : batch plan19 3007 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3010 : batch plan19 3010 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3013 : batch plan19 3013 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3016 : batch plan19 3016 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3019 : batch plan19 3019 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3022 : batch plan19 3022 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3025 : batch plan19 3025 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_77 : RangeOK plan19 2992 3028 :=
  (stitch (stitch (stitch (ofBatch line19_2992) (stitch (ofBatch line19_2995) (ofBatch line19_2998))) (stitch (ofBatch line19_3001) (stitch (ofBatch line19_3004) (ofBatch line19_3007)))) (stitch (stitch (ofBatch line19_3010) (stitch (ofBatch line19_3013) (ofBatch line19_3016))) (stitch (ofBatch line19_3019) (stitch (ofBatch line19_3022) (ofBatch line19_3025)))))

end SunPack
end

-- SunCheck19Part78
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3028 : batch plan19 3028 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3031 : batch plan19 3031 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3034 : batch plan19 3034 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3037 : batch plan19 3037 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3040 : batch plan19 3040 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3043 : batch plan19 3043 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3046 : batch plan19 3046 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3049 : batch plan19 3049 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3052 : batch plan19 3052 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3055 : batch plan19 3055 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3058 : batch plan19 3058 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3061 : batch plan19 3061 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_78 : RangeOK plan19 3028 3064 :=
  (stitch (stitch (stitch (ofBatch line19_3028) (stitch (ofBatch line19_3031) (ofBatch line19_3034))) (stitch (ofBatch line19_3037) (stitch (ofBatch line19_3040) (ofBatch line19_3043)))) (stitch (stitch (ofBatch line19_3046) (stitch (ofBatch line19_3049) (ofBatch line19_3052))) (stitch (ofBatch line19_3055) (stitch (ofBatch line19_3058) (ofBatch line19_3061)))))

end SunPack
end

-- SunCheck19Part79
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3064 : batch plan19 3064 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3067 : batch plan19 3067 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3070 : batch plan19 3070 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3073 : batch plan19 3073 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3076 : batch plan19 3076 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3079 : batch plan19 3079 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3082 : batch plan19 3082 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3085 : batch plan19 3085 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3088 : batch plan19 3088 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3091 : batch plan19 3091 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3094 : batch plan19 3094 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3097 : batch plan19 3097 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_79 : RangeOK plan19 3064 3100 :=
  (stitch (stitch (stitch (ofBatch line19_3064) (stitch (ofBatch line19_3067) (ofBatch line19_3070))) (stitch (ofBatch line19_3073) (stitch (ofBatch line19_3076) (ofBatch line19_3079)))) (stitch (stitch (ofBatch line19_3082) (stitch (ofBatch line19_3085) (ofBatch line19_3088))) (stitch (ofBatch line19_3091) (stitch (ofBatch line19_3094) (ofBatch line19_3097)))))

end SunPack
end

-- SunCheck19Part80
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3100 : batch plan19 3100 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3103 : batch plan19 3103 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3106 : batch plan19 3106 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3109 : batch plan19 3109 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3112 : batch plan19 3112 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3115 : batch plan19 3115 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3118 : batch plan19 3118 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3121 : batch plan19 3121 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3124 : batch plan19 3124 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3127 : batch plan19 3127 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3130 : batch plan19 3130 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3133 : batch plan19 3133 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_80 : RangeOK plan19 3100 3136 :=
  (stitch (stitch (stitch (ofBatch line19_3100) (stitch (ofBatch line19_3103) (ofBatch line19_3106))) (stitch (ofBatch line19_3109) (stitch (ofBatch line19_3112) (ofBatch line19_3115)))) (stitch (stitch (ofBatch line19_3118) (stitch (ofBatch line19_3121) (ofBatch line19_3124))) (stitch (ofBatch line19_3127) (stitch (ofBatch line19_3130) (ofBatch line19_3133)))))

end SunPack
end

-- SunCheck19Part81
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3136 : batch plan19 3136 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3139 : batch plan19 3139 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3142 : batch plan19 3142 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3145 : batch plan19 3145 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3148 : batch plan19 3148 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3151 : batch plan19 3151 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3154 : batch plan19 3154 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3157 : batch plan19 3157 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3160 : batch plan19 3160 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3163 : batch plan19 3163 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3166 : batch plan19 3166 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3169 : batch plan19 3169 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_81 : RangeOK plan19 3136 3172 :=
  (stitch (stitch (stitch (ofBatch line19_3136) (stitch (ofBatch line19_3139) (ofBatch line19_3142))) (stitch (ofBatch line19_3145) (stitch (ofBatch line19_3148) (ofBatch line19_3151)))) (stitch (stitch (ofBatch line19_3154) (stitch (ofBatch line19_3157) (ofBatch line19_3160))) (stitch (ofBatch line19_3163) (stitch (ofBatch line19_3166) (ofBatch line19_3169)))))

end SunPack
end

-- SunCheck19Part82
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3172 : batch plan19 3172 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3175 : batch plan19 3175 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3178 : batch plan19 3178 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3181 : batch plan19 3181 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3184 : batch plan19 3184 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3187 : batch plan19 3187 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3190 : batch plan19 3190 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3193 : batch plan19 3193 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3196 : batch plan19 3196 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3199 : batch plan19 3199 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3202 : batch plan19 3202 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3205 : batch plan19 3205 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_82 : RangeOK plan19 3172 3208 :=
  (stitch (stitch (stitch (ofBatch line19_3172) (stitch (ofBatch line19_3175) (ofBatch line19_3178))) (stitch (ofBatch line19_3181) (stitch (ofBatch line19_3184) (ofBatch line19_3187)))) (stitch (stitch (ofBatch line19_3190) (stitch (ofBatch line19_3193) (ofBatch line19_3196))) (stitch (ofBatch line19_3199) (stitch (ofBatch line19_3202) (ofBatch line19_3205)))))

end SunPack
end

-- SunCheck19Part83
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3208 : batch plan19 3208 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3211 : batch plan19 3211 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3214 : batch plan19 3214 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3217 : batch plan19 3217 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3220 : batch plan19 3220 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3223 : batch plan19 3223 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3226 : batch plan19 3226 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3229 : batch plan19 3229 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3232 : batch plan19 3232 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3235 : batch plan19 3235 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3238 : batch plan19 3238 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3241 : batch plan19 3241 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_83 : RangeOK plan19 3208 3244 :=
  (stitch (stitch (stitch (ofBatch line19_3208) (stitch (ofBatch line19_3211) (ofBatch line19_3214))) (stitch (ofBatch line19_3217) (stitch (ofBatch line19_3220) (ofBatch line19_3223)))) (stitch (stitch (ofBatch line19_3226) (stitch (ofBatch line19_3229) (ofBatch line19_3232))) (stitch (ofBatch line19_3235) (stitch (ofBatch line19_3238) (ofBatch line19_3241)))))

end SunPack
end

-- SunCheck19Part84
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3244 : batch plan19 3244 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3247 : batch plan19 3247 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3250 : batch plan19 3250 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3253 : batch plan19 3253 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3256 : batch plan19 3256 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3259 : batch plan19 3259 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3262 : batch plan19 3262 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3265 : batch plan19 3265 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3268 : batch plan19 3268 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3271 : batch plan19 3271 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3274 : batch plan19 3274 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3277 : batch plan19 3277 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_84 : RangeOK plan19 3244 3280 :=
  (stitch (stitch (stitch (ofBatch line19_3244) (stitch (ofBatch line19_3247) (ofBatch line19_3250))) (stitch (ofBatch line19_3253) (stitch (ofBatch line19_3256) (ofBatch line19_3259)))) (stitch (stitch (ofBatch line19_3262) (stitch (ofBatch line19_3265) (ofBatch line19_3268))) (stitch (ofBatch line19_3271) (stitch (ofBatch line19_3274) (ofBatch line19_3277)))))

end SunPack
end

-- SunCheck19Part85
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3280 : batch plan19 3280 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3283 : batch plan19 3283 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3286 : batch plan19 3286 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3289 : batch plan19 3289 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3292 : batch plan19 3292 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3295 : batch plan19 3295 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3298 : batch plan19 3298 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3301 : batch plan19 3301 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3304 : batch plan19 3304 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3307 : batch plan19 3307 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3310 : batch plan19 3310 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3313 : batch plan19 3313 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_85 : RangeOK plan19 3280 3316 :=
  (stitch (stitch (stitch (ofBatch line19_3280) (stitch (ofBatch line19_3283) (ofBatch line19_3286))) (stitch (ofBatch line19_3289) (stitch (ofBatch line19_3292) (ofBatch line19_3295)))) (stitch (stitch (ofBatch line19_3298) (stitch (ofBatch line19_3301) (ofBatch line19_3304))) (stitch (ofBatch line19_3307) (stitch (ofBatch line19_3310) (ofBatch line19_3313)))))

end SunPack
end

-- SunCheck19Part86
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3316 : batch plan19 3316 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3319 : batch plan19 3319 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3322 : batch plan19 3322 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3325 : batch plan19 3325 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3328 : batch plan19 3328 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3331 : batch plan19 3331 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3334 : batch plan19 3334 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3337 : batch plan19 3337 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3340 : batch plan19 3340 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3343 : batch plan19 3343 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3346 : batch plan19 3346 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3349 : batch plan19 3349 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_86 : RangeOK plan19 3316 3352 :=
  (stitch (stitch (stitch (ofBatch line19_3316) (stitch (ofBatch line19_3319) (ofBatch line19_3322))) (stitch (ofBatch line19_3325) (stitch (ofBatch line19_3328) (ofBatch line19_3331)))) (stitch (stitch (ofBatch line19_3334) (stitch (ofBatch line19_3337) (ofBatch line19_3340))) (stitch (ofBatch line19_3343) (stitch (ofBatch line19_3346) (ofBatch line19_3349)))))

end SunPack
end

-- SunCheck19Part87
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3352 : batch plan19 3352 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3355 : batch plan19 3355 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3358 : batch plan19 3358 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3361 : batch plan19 3361 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3364 : batch plan19 3364 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3367 : batch plan19 3367 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3370 : batch plan19 3370 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3373 : batch plan19 3373 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3376 : batch plan19 3376 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3379 : batch plan19 3379 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3382 : batch plan19 3382 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3385 : batch plan19 3385 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_87 : RangeOK plan19 3352 3388 :=
  (stitch (stitch (stitch (ofBatch line19_3352) (stitch (ofBatch line19_3355) (ofBatch line19_3358))) (stitch (ofBatch line19_3361) (stitch (ofBatch line19_3364) (ofBatch line19_3367)))) (stitch (stitch (ofBatch line19_3370) (stitch (ofBatch line19_3373) (ofBatch line19_3376))) (stitch (ofBatch line19_3379) (stitch (ofBatch line19_3382) (ofBatch line19_3385)))))

end SunPack
end

-- SunCheck19Part88
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3388 : batch plan19 3388 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3391 : batch plan19 3391 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3394 : batch plan19 3394 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3397 : batch plan19 3397 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3400 : batch plan19 3400 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3403 : batch plan19 3403 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3406 : batch plan19 3406 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3409 : batch plan19 3409 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3412 : batch plan19 3412 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3415 : batch plan19 3415 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3418 : batch plan19 3418 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3421 : batch plan19 3421 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_88 : RangeOK plan19 3388 3424 :=
  (stitch (stitch (stitch (ofBatch line19_3388) (stitch (ofBatch line19_3391) (ofBatch line19_3394))) (stitch (ofBatch line19_3397) (stitch (ofBatch line19_3400) (ofBatch line19_3403)))) (stitch (stitch (ofBatch line19_3406) (stitch (ofBatch line19_3409) (ofBatch line19_3412))) (stitch (ofBatch line19_3415) (stitch (ofBatch line19_3418) (ofBatch line19_3421)))))

end SunPack
end

-- SunCheck19Part89
section

namespace SunPack
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3424 : batch plan19 3424 3 = true := by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
private theorem line19_3427 : batch plan19 3427 3 = true := by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000 in
theorem check19_89 : RangeOK plan19 3424 3430 :=
  (stitch (ofBatch line19_3424) (ofBatch line19_3427))

end SunPack
end

open SunPack
set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H1_R2_H1_R1.H2 := by
  have checked : RangeOK plan19 1804 3430 := (stitch (stitch (stitch (stitch (stitch check19_44 check19_45) (stitch check19_46 (stitch check19_47 check19_48))) (stitch (stitch check19_49 (stitch check19_50 check19_51)) (stitch check19_52 (stitch check19_53 check19_54)))) (stitch (stitch (stitch check19_55 (stitch check19_56 check19_57)) (stitch check19_58 (stitch check19_59 check19_60))) (stitch (stitch check19_61 (stitch check19_62 check19_63)) (stitch check19_64 (stitch check19_65 check19_66))))) (stitch (stitch (stitch (stitch check19_67 check19_68) (stitch check19_69 (stitch check19_70 check19_71))) (stitch (stitch check19_72 (stitch check19_73 check19_74)) (stitch check19_75 (stitch check19_76 check19_77)))) (stitch (stitch (stitch check19_78 (stitch check19_79 check19_80)) (stitch check19_81 (stitch check19_82 check19_83))) (stitch (stitch check19_84 (stitch check19_85 check19_86)) (stitch check19_87 (stitch check19_88 check19_89))))))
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
