import OMAReductions.R_OeisA2326_conjecture2_R1_H2_R3


open scoped BigOperators Nat

private theorem factorial_two_mul_eq_odd_product (h : ℕ) :
    (2 * h) ! = 2 ^ h * h ! * ∏ i ∈ Finset.range h, (2 * i + 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
      rw [show 2 * (h + 1) = 2 * h + 1 + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, ih, Nat.factorial_succ,
        pow_succ, Finset.prod_range_succ]
      ring

/-- The shifted odd factors for `p = 2 * h + 1` have product `2 ^ (2 * h)`
times the unshifted product. -/
theorem oddProduct_identity (h : ℕ) :
    2 ^ (2 * h) * (∏ i ∈ Finset.range h, (2 * i + 1)) =
      ∏ i ∈ Finset.range h, ((2 * h + 1) + (2 * i + 1)) := by
  have split : (2 * h) ! = h ! * ∏ i ∈ Finset.range h, (h + i + 1) := by
    rw [Nat.factorial_eq_prod_range_add_one (2 * h), two_mul, Finset.prod_range_add,
      Finset.prod_range_add_one_eq_factorial]
  have upper : 2 ^ h * (∏ i ∈ Finset.range h, (2 * i + 1)) =
      ∏ i ∈ Finset.range h, (h + i + 1) := by
    apply Nat.mul_left_cancel (Nat.factorial_pos h)
    calc
      h ! * (2 ^ h * ∏ i ∈ Finset.range h, (2 * i + 1)) = (2 * h) ! := by
        rw [factorial_two_mul_eq_odd_product]
        ac_rfl
      _ = _ := split
  have shifted : (∏ i ∈ Finset.range h, ((2 * h + 1) + (2 * i + 1))) =
      2 ^ h * ∏ i ∈ Finset.range h, (h + i + 1) := by
    simp_rw [show ∀ i : ℕ, (2 * h + 1) + (2 * i + 1) = 2 * (h + i + 1) by
      intro i
      omega]
    rw [Finset.prod_mul_distrib]
    simp
  rw [shifted, two_mul h, pow_add, mul_assoc, upper]

/-- Every odd factor indexed by `range (p / 2)` is positive and smaller than `p`. -/
theorem oddProduct_coprime {p : ℕ} (hp : Nat.Prime p) :
    Nat.Coprime p (∏ i ∈ Finset.range (p / 2), (2 * i + 1)) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro i hi
  have hi' := Finset.mem_range.mp hi
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have hle : p ≤ 2 * i + 1 := Nat.le_of_dvd (by omega) hd
  omega

open scoped BigOperators

private theorem sum_range_odds_evens {R : Type*} [AddCommMonoid R] (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range (2 * n + 1), f i) =
      f 0 + (∑ i ∈ Finset.range n, f (2 * i + 1)) +
        (∑ i ∈ Finset.range n, f (2 * i + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ (f := fun i => f (2 * i + 1)),
      Finset.sum_range_succ (f := fun i => f (2 * i + 2))]
    rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega]
    ac_rfl

private theorem sum_range_sq {R : Type*} [CommRing R] (f : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range n, f i) ^ 2 =
      (∑ i ∈ Finset.range n, f i ^ 2) +
        2 * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, f i * f j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [Finset.sum_range_succ (n := n)]
    have hcross := Finset.sum_mul (s := Finset.range n) (f := f) (a := f n)
    rw [add_sq, ih, ← hcross]
    ring

namespace ZMod

variable {p : ℕ} [Fact p.Prime]

private theorem two_ne_zero_of_five_le (hp : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega : 2 < p)
    ((natCast_eq_zero_iff 2 p).mp h)

/-- The reciprocal squares of the positive odd integers below a prime `p ≥ 5`
sum to zero modulo `p`. -/
theorem sum_odd_inv_sq_eq_zero (hp : 5 ≤ p) :
    (∑ i ∈ Finset.range (p / 2), (((2 * i + 1 : ℕ) : ZMod p)⁻¹) ^ 2) = 0 := by
  have hp_odd : p = 2 * (p / 2) + 1 := by
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    omega
  let f (i : ℕ) : ZMod p := ((i : ZMod p)⁻¹) ^ 2
  have hsum : (∑ i ∈ Finset.range p, f i) = 0 := by
    calc
      (∑ i ∈ Finset.range p, f i) = ∑ x : ZMod p, (x⁻¹) ^ 2 := by
        refine Finset.sum_nbij' (fun i : ℕ => (i : ZMod p)) ZMod.val
          (fun _ _ => Finset.mem_univ _) (fun x _ => Finset.mem_range.mpr x.val_lt)
          (fun i hi => val_natCast_of_lt (Finset.mem_range.mp hi))
          (fun x _ => natCast_zmod_val x) (fun _ _ => rfl)
      _ = ∑ x : ZMod p, x ^ 2 :=
        Fintype.sum_equiv (Equiv.inv (ZMod p)) _ _ (fun _ => rfl)
      _ = 0 := FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by rw [ZMod.card]; omega)
  have heven : (∑ i ∈ Finset.range (p / 2), f (2 * i + 2)) =
      ∑ i ∈ Finset.range (p / 2), f (2 * i + 1) := by
    rw [← Finset.sum_range_reflect (fun i => f (2 * i + 1)) (p / 2)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    have hcast : ((2 * i + 2 : ℕ) : ZMod p) +
        ((2 * (p / 2 - 1 - i) + 1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, show 2 * i + 2 + (2 * (p / 2 - 1 - i) + 1) = p by omega,
        natCast_self]
    simp only [f, eq_neg_of_add_eq_zero_left hcast, inv_neg, neg_sq]
  have hsplit := sum_range_odds_evens f (p / 2)
  conv at hsplit => lhs; rw [← hp_odd]
  have hzero : f 0 = 0 := by simp [f]
  rw [hsum, hzero, zero_add, heven, ← two_mul] at hsplit
  exact (mul_eq_zero.mp hsplit.symm).resolve_left (two_ne_zero_of_five_le hp)

/-- If the odd reciprocal sum vanishes modulo `p ≥ 5`, so does the sum of products
of two distinct odd reciprocals, counted once per pair. -/
theorem sum_odd_inv_pair_eq_zero (hp : 5 ≤ p)
    (hsum : (∑ i ∈ Finset.range (p / 2), ((2 * i + 1 : ℕ) : ZMod p)⁻¹) = 0) :
    (∑ j ∈ Finset.range (p / 2), ∑ i ∈ Finset.range j,
      ((2 * i + 1 : ℕ) : ZMod p)⁻¹ * ((2 * j + 1 : ℕ) : ZMod p)⁻¹) = 0 := by
  have hsq := sum_range_sq (fun i => ((2 * i + 1 : ℕ) : ZMod p)⁻¹) (p / 2)
  rw [hsum, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_odd_inv_sq_eq_zero hp, zero_add] at hsq
  exact (mul_eq_zero.mp hsq.symm).resolve_left (two_ne_zero_of_five_le hp)

end ZMod

namespace HarmonicCube
open Finset

theorem quadratic_product {R : Type*} [CommRing R] {z : R} (hz : z^3=0) (a : ℕ→R) (k : ℕ) :
    2*((∏ i ∈ range k, (1+z*a i))-1) =
      2*z*(∑ i ∈ range k, a i)+z^2*((∑ i ∈ range k, a i)^2-∑ i ∈ range k, (a i)^2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ,sum_range_succ,sum_range_succ]
    linear_combination (1+z*a k)*ih + a k*((∑ i ∈ range k,a i)^2-∑ i ∈ range k,(a i)^2)*hz

/-- With a vanishing quadratic power sum, a cubic Wieferich congruence is equivalent to one additive congruence. -/
theorem compare {p k m : ℕ} (hp : p.Prime) (large : 2<p) (u : ℕ→ℕ)
    (sqsum : p ∣ ∑ i ∈ range k,(u i)^2)
    (product : (m : ZMod (p^3)) = ∏ i ∈ range k, (1+(p:ZMod (p^3))*(u i:ℕ))) (hm : 1 ≤ m) :
    p^3 ∣ m-1 ↔ p^2 ∣ ∑ i ∈ range k,u i := by
  let R := ZMod (p^3)
  let S := ∑ i ∈ range k,u i
  let Q := ∑ i ∈ range k,(u i)^2
  have hz : (p:R)^3=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff (p^3) (p^3)).mpr dvd_rfl
  have qzero : (p:R)^2*(Q:R)=0 := by
    obtain ⟨t,e⟩ := sqsum
    change Q = p*t at e
    rw [e,Nat.cast_mul]; linear_combination (t:R)*hz
  have eq := quadratic_product hz (fun i => (u i:R)) k
  rw [←product] at eq
  have scast : (S:R)=∑ i ∈ range k,(u i:R) := Nat.cast_sum (R:=R) _ _
  have qcast : (Q:R)=∑ i ∈ range k,(u i:R)^2 := by
    exact (Nat.cast_sum (R:=R) (range k) (fun i => (u i)^2)).trans (sum_congr rfl (fun i _ => Nat.cast_pow _ _))
  rw [←scast,←qcast] at eq
  have two : IsUnit (2:R) := by
    exact_mod_cast (ZMod.isUnit_natCast_iff_not_dvd_pow (a:=2) hp (by decide : 0<3)).mpr (Nat.not_dvd_of_pos_of_lt (by decide) large)
  have fac : IsUnit ((2:R)+p*S) := by
    have h : ¬p ∣ 2+p*S := by rw [Nat.dvd_add_left (dvd_mul_right p S)]; exact Nat.not_dvd_of_pos_of_lt (by decide) large
    exact_mod_cast (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0<3)).mpr h
  have e : (2:R)*((m:R)-1)=(p*S)*(2+p*S) := by linear_combination eq-qzero
  have goal : ((m:R)-1=0) ↔ (p:R)*S=0 := by rw [←two.mul_right_eq_zero, e,fac.mul_left_eq_zero]
  have cast : ((m-1:ℕ):R)=(m:R)-1 := by rw [Nat.cast_sub hm,Nat.cast_one]
  rw [←cast,←Nat.cast_mul,ZMod.natCast_eq_zero_iff,ZMod.natCast_eq_zero_iff,pow_succ',Nat.mul_dvd_mul_iff_left hp.pos] at goal
  simpa only [←pow_succ',S] using goal

end HarmonicCube

namespace HarmonicCube
open Finset

private theorem inverse_reduces {p k : ℕ} (hk : k ∣ p^3) (a u : ℕ)
    (ha : (a:ZMod (p^3))*(u:ℕ)=1) : (u:ZMod k)=(a:ZMod k)⁻¹ := by
  apply (ZMod.inv_eq_of_mul_eq_one _ _ _ ?_).symm
  simpa only [map_mul,map_natCast,map_one] using congrArg (ZMod.castHom hk (ZMod k)) ha

/-- A prime cube divides the base-two Fermat difference iff the odd reciprocal sum vanishes modulo its square. -/
theorem harmonic_criterion {p : ℕ} (hp : p.Prime) (big : 5 ≤ p) :
    p^3 ∣ 2^(p-1)-1 ↔ (∑ i ∈ range (p/2), (((2*i+1:ℕ):ZMod (p^2))⁻¹))=0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let R := ZMod (p^3)
  let h := p/2
  let d (i : ℕ) := 2*i+1
  let u (i : ℕ) := ((d i:R)⁻¹).val
  have half : p=2*h+1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega); dsimp [h]; omega
  have inv (i : ℕ) (hi : i∈range h) : (d i:R)*(u i:ℕ)=1 := by
    have small : d i < p := by dsimp [d]; have := mem_range.mp hi; omega
    exact ZMod.mul_val_inv ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by dsimp [d]; omega) small)).symm.pow_right _)
  have sqsum : p ∣ ∑ i ∈ range h, (u i)^2 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_sum]
    convert ZMod.sum_odd_inv_sq_eq_zero big using 1
    apply sum_congr rfl
    intro i hi
    rw [Nat.cast_pow,inverse_reduces (dvd_pow_self _ (by decide : 3≠0)) _ _ (inv i hi)]
  have power : (2:R)^(p-1) * (∏ i ∈ range h,(d i:R)) = ∏ i ∈ range h,((p:R)+(d i:R)) := by
    have e := oddProduct_identity h
    rw [←half, show 2*h=p-1 by omega] at e
    change (2 : ZMod (p^3))^(p-1) * (∏ i ∈ range h,(d i:ZMod (p^3))) = _
    change 2^(p-1) * (∏ i ∈ range h,d i) = ∏ i ∈ range h,(p+d i) at e
    have ce : ((2^(p-1) * (∏ i ∈ range h,d i):ℕ):ZMod (p^3)) = ((∏ i ∈ range h,(p+d i):ℕ):ZMod (p^3)) := congrArg _ e
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,Nat.cast_add] using ce
  have product : (2:R)^(p-1)=∏ i ∈ range h,(1+(p:R)*(u i:ℕ)) := by
    apply IsUnit.mul_right_cancel (b:=∏ i ∈ range h,(d i:R))
    · rw [←Nat.cast_prod]; exact (ZMod.isUnit_iff_coprime _ _).mpr ((oddProduct_coprime hp).symm.pow_right _)
    rw [power,←prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    linear_combination -(p:R)*(inv i hi)
  have cr := compare hp (by omega) u sqsum (by simpa only [Nat.cast_pow,Nat.cast_ofNat] using product) (Nat.one_le_two_pow (n:=p-1))
  rw [cr,←ZMod.natCast_eq_zero_iff,Nat.cast_sum]
  have e : (∑ i ∈ range h,(u i:ZMod (p^2))) = ∑ i ∈ range h,(d i:ZMod (p^2))⁻¹ :=
    sum_congr rfl fun i hi => inverse_reduces (pow_dvd_pow p (by decide : 2≤3)) _ _ (inv i hi)
  rw [e]

end HarmonicCube

theorem OMA.solution : OMA.R_OeisA2326_conjecture2_R1_H2_R3.H1 := by
  exact fun _ hp big => HarmonicCube.harmonic_criterion hp big
