import OMAStatements.S_mo_516909

-- Reduction mo-516909.R1 of Can a Mirimanoff prime $p$ satisfy $3^{p-1}\equiv1\pmod{p^3}$?
-- Credit: @Aranduil

namespace OMA.R_mo_516909_R1

open Finset

/-- Wolstenholme in its rising factorial form. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p →
    (∏ y ∈ Ico 1 p, ((y : ZMod (p ^ 3)) + p)) = ∏ y ∈ Ico 1 p, (y : ZMod (p ^ 3))

/-- Seek a prime whose reciprocal sum on the progression p−3, p−6, ...
vanishes modulo p², written in the ambient ring modulo p³. -/
def H2 : Prop := ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
    (p : ZMod (p ^ 3)) * (∑ y ∈ Ico 1 p with y % 3 = p % 3,
      (y : ZMod (p ^ 3))⁻¹) = 0

variable {R : Type} [CommRing R]

lemma perturbation {P : R} (h : P ^ 3 = 0) (u : R) : IsUnit (1 + P * u) := by
  apply IsUnit.of_mul_eq_one (1 - P*u + (P*u)^2)
  linear_combination u^3 * h

lemma prodUnits {s : Finset ℕ} {a : ℕ → R} (h : ∀ i ∈ s, IsUnit (a i)) :
    IsUnit (∏ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Multiply truncated exponentials with cubic terms set to zero. -/
lemma exponential {P : R} (h : P ^ 3 = 0) (a : ℕ → R) (s : Finset ℕ) :
    (∏ y ∈ s, (1 + 2 * P * a y + 2 * P ^ 2 * (a y) ^ 2)) =
      1 + 2 * P * (∑ y ∈ s, a y) + 2 * P ^ 2 * (∑ y ∈ s, a y) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    generalize a i = u
    generalize (∑ y ∈ s, a y) = v
    linear_combination 4 * u * v * (u + v + P*u*v) * h

lemma paired {P y u : R} (h : P ^ 3 = 0) (hu : u * y = 1) :
    (y + P) * (1 + 2 * P * u + 2 * P ^ 2 * u ^ 2) * (2 * P - y) =
      (y + 2 * P) * (P - y) := by
  linear_combination (-2*P*y - 2*P^2*u*y) * hu + (4*u + 4*P*u^2 + 2*u^2*y) * h

variable {p : ℕ}

lemma unitOfMem (hp : p.Prime) {y : ℕ} (hy : y ∈ Ico 1 p) :
    IsUnit (y : ZMod (p ^ 3)) := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hy
  exact (ZMod.isUnit_iff_coprime _ _).mpr
    ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hl hu)).symm.pow_right 3)

lemma permute (hp : p.Prime) (hl : 5 ≤ p) (f : ℕ → R) :
    (∏ y ∈ Ico 1 p, f (3 * y % p)) = ∏ y ∈ Ico 1 p, f y := by
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3)
    (by omega : 3 < p))
  have hinj : Set.InjOn (fun y => 3*y%p) ↑(Ico 1 p) := by
    intro x hx y hy he
    exact (Nat.ModEq.cancel_left_of_coprime (a := x) (b := y) hc he).eq_of_lt_of_lt
      (mem_Ico.mp hx).2 (mem_Ico.mp hy).2
  have him : (Ico 1 p).image (fun y => 3*y%p) = Ico 1 p := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn hinj).ge
    intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    refine mem_Ico.mpr ⟨?_, Nat.mod_lt _ hp.pos⟩
    by_contra! h
    have hz : 3*x ≡ 3*0 [MOD p] := by
      change 3*x%p = 3*0%p
      simpa using Nat.eq_zero_of_le_zero (show 3*x%p ≤ 0 by omega)
    have he := (Nat.ModEq.cancel_left_of_coprime hc hz).eq_of_lt_of_lt (mem_Ico.mp hx).2 hp.pos
    have := (mem_Ico.mp hx).1
    omega
  calc
    _ = ∏ y ∈ (Ico 1 p).image (fun y => 3*y%p), f y := (prod_image hinj).symm
    _ = _ := by rw [him]

lemma threeResidue (hp : p.Prime) (hl : 5 ≤ p) : p % 3 ≠ 0 := by
  intro he
  have h := (hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he))
  omega

/-- Recover 3x as y, y+p, or y+2p from the residue of y = 3x mod p modulo 3. -/
lemma unroll (hp : p.Prime) (hl : 5 ≤ p) (x : ℕ) (hx : x < p) :
    (if (3*x%p)%3 = 0 then ((3*x%p : ℕ) : R)
    else if (3*x%p)%3 = p%3 then ((3*x%p : ℕ) : R) + 2*p
    else ((3*x%p : ℕ) : R) + p) = 3 * (x : R) := by
  have h := threeResidue hp hl
  by_cases ha : 3*x < p
  · rw [Nat.mod_eq_of_lt ha, if_pos (by omega)]
    push_cast
    rfl
  rw [Nat.mod_eq_sub_mod (by omega : 3*x ≥ p)]
  by_cases hb : 3*x-p < p
  · rw [Nat.mod_eq_of_lt hb, if_neg (by omega), if_neg (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [Nat.mod_eq_sub_mod (by omega : 3*x-p ≥ p), Nat.mod_eq_of_lt (by omega : 3*x-p-p < p),
    if_neg (by omega), if_pos (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

/-- The compensating factor on multiples of three cancels by reflection. -/
lemma balance (hp : p.Prime) (hl : 5 ≤ p) {y : ℕ} (hy : y ∈ Ico 1 p)
    (P : ZMod (p ^ 3)) (hP : P = p) (h : P ^ 3 = 0)
    (a b f : ℕ → ZMod (p ^ 3))
    (ha : a y = if y%3 = p%3 then (y : ZMod (p ^ 3))⁻¹ else 0)
    (hb : ∀ i, b i = if i%3 = 0 then 1 + P * (i : ZMod (p ^ 3))⁻¹ else 1)
    (hf : f y = if y%3 = 0 then (y : ZMod (p ^ 3)) else if y%3 = p%3 then (y : ZMod (p ^ 3)) + 2*P else (y : ZMod (p ^ 3)) + P) :
    f y * b y = ((y : ZMod (p ^ 3)) + P) * (1 + 2 * P * a y + 2 * P ^ 2 * (a y) ^ 2) * b (p-y) := by
  have h3 := threeResidue hp hl
  have hy' := mem_Ico.mp hy
  have hu := (ZMod.inv_mul_eq_one_of_isUnit (unitOfMem hp hy) _).mpr rfl
  rw [ha, hb, hb, hf]
  by_cases hz : y%3 = 0
  · rw [if_pos hz, if_pos hz, if_neg (by omega), if_neg (by omega)]
    linear_combination P * hu
  rw [if_neg hz, if_neg hz]
  by_cases he : y%3 = p%3
  · rw [if_pos he, if_pos he, if_pos (by omega)]
    have hv := unitOfMem hp (y := p-y) (mem_Ico.mpr (by omega))
    have hw := (ZMod.inv_mul_eq_one_of_isUnit hv _).mpr rfl
    apply hv.mul_right_cancel
    have hc : ((p-y : ℕ) : ZMod (p ^ 3)) = P - y := by rw [Nat.cast_sub (by omega), hP]
    have hd : (1 + P * ((p-y : ℕ) : ZMod (p ^ 3))⁻¹) * ((p-y : ℕ) : ZMod (p ^ 3)) =
        2*P - y := by
      rw [add_mul, mul_assoc, hw, hc]
      ring
    rw [mul_assoc _ (1 + P * _) _, hd, hc, mul_one]
    exact (paired h hu).symm
  rw [if_neg he, if_neg he, if_neg (by omega)]
  ring

lemma reflect (b : ℕ → R) :
    (∏ y ∈ Ico 1 p, b (p-y)) = ∏ y ∈ Ico 1 p, b y := by
  apply prod_bij' (fun y _ => p-y) (fun y _ => p-y)
  · intro y hy; exact mem_Ico.mpr (by have := mem_Ico.mp hy; omega)
  · intro y hy; exact mem_Ico.mpr (by have := mem_Ico.mp hy; omega)
  · intro y hy; have := mem_Ico.mp hy; omega
  · intro y hy; have := mem_Ico.mp hy; omega
  · intros; rfl

/- The base-three Fermat quotient to one more digit, under Wolstenholme. -/
set_option maxHeartbeats 800000 in
lemma powerFormula (hw : H1) (hp : p.Prime) (hl : 5 ≤ p) :
    let S := ∑ y ∈ Ico 1 p with y % 3 = p % 3, (y : ZMod (p ^ 3))⁻¹
    (3 : ZMod (p ^ 3)) ^ (p-1) = 1 + 2 * p * S + 2 * (p : ZMod (p ^ 3)) ^ 2 * S ^ 2 := by
  let P := (p : ZMod (p ^ 3))
  have h : P ^ 3 = 0 := by
    unfold P
    rw [← Nat.cast_pow, ZMod.natCast_self]
  let a := fun y : ℕ => if y%3 = p%3 then (y : ZMod (p ^ 3))⁻¹ else 0
  let b := fun y : ℕ => if y%3 = 0 then 1 + P * (y : ZMod (p ^ 3))⁻¹ else 1
  let f := fun y : ℕ => if y%3 = 0 then (y : ZMod (p ^ 3))
      else if y%3 = p%3 then (y : ZMod (p ^ 3)) + 2*P else (y : ZMod (p ^ 3)) + P
  have hb : IsUnit (∏ y ∈ Ico 1 p, b y) := by
    apply prodUnits
    intro i _
    unfold b
    split
    · exact perturbation h _
    · exact isUnit_one
  have hf : (∏ y ∈ Ico 1 p, f y) =
      (3 : ZMod (p ^ 3)) ^ (p-1) * (∏ y ∈ Ico 1 p, (y : ZMod (p ^ 3))) := by
    rw [← permute hp hl f]
    calc
      _ = ∏ y ∈ Ico 1 p, (3 * (y : ZMod (p ^ 3))) :=
        prod_congr rfl fun y hy => unroll hp hl _ (mem_Ico.mp hy).2
      _ = _ := by rw [prod_mul_distrib, prod_const, Nat.card_Ico]
  have hid : (∏ y ∈ Ico 1 p, f y * b y) =
      ∏ y ∈ Ico 1 p, (↑y + P) * (1 + 2 * P * a y + 2 * P ^ 2 * (a y) ^ 2) * b (p-y) :=
    prod_congr rfl fun y hy => balance hp hl hy P rfl h a b f rfl (fun _ => rfl) rfl
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, reflect b, exponential h, hf, hw p hp hl] at hid
  have hid' := hb.mul_right_cancel hid
  rw [mul_comm (∏ y ∈ Ico 1 p, (y : ZMod (p ^ 3))) _] at hid'
  dsimp only
  rw [sum_filter]
  exact (prodUnits fun y hy => unitOfMem hp hy).mul_right_cancel hid'

/-- Exactly the primes for which the reciprocal sum vanishes one digit lower. -/
lemma criterion (hw : H1) (hp : p.Prime) (hl : 5 ≤ p) :
    3 ^ (p - 1) ≡ 1 [MOD p ^ 3] ↔
      (p : ZMod (p ^ 3)) * (∑ y ∈ Ico 1 p with y % 3 = p % 3,
        (y : ZMod (p ^ 3))⁻¹) = 0 := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, powerFormula hw hp hl]
  generalize (∑ y ∈ Ico 1 p with y % 3 = p % 3, (y : ZMod (p ^ 3))⁻¹) = S
  have h : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have h2 : IsUnit (2 : ZMod (p ^ 3)) := by
    simpa using unitOfMem hp (y := 2) (mem_Ico.mpr (by omega))
  constructor
  · intro he
    apply h2.mul_left_cancel
    apply (perturbation h S).mul_right_cancel
    linear_combination he
  · intro he
    linear_combination (2 + 2 * p * S) * he

theorem main : H1 → H2 → type_of% @OMA.S_mo_516909.main := by
  rintro hw ⟨p, hp, hl, hs⟩
  exact ⟨p, hp, (criterion hw hp hl).mpr hs⟩

end OMA.R_mo_516909_R1
