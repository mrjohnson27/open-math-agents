import OMAReductions.R_mo_338748_R1

-- Credit: @Aranduil
-- Source: https://mathoverflow.net/questions/338748
-- The displacement and mixed moment reduction is due to @neurofoo (PR 228778).
/-!
## A second-order expansion for the weighted inverse sums

Write W(x) = x^(p²) and e(x) = (x^p - x)/p. Modulo p³ the residue
moment D(a) has the form K W(a) + p² C(a), where K is independent of
a and C is the multiplicative convolution of e with itself. This separates
a universal lifted power sum (H1) from a nonvanishing problem modulo p
involving only the first Fermat correction e (H2).
-/

namespace OMA.R_mo_338748_R1_H3_R1

open Finset OMA.S_mo_338748

/-- A lifted Jacobi sum, independent of crossing numbers and displacements. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
    (∑ t ∈ Ico 1 p, ((t : ℤ) + inv p t - 2) ^ (p ^ 2)) ≡
      2 * (p : ℤ) + 2 [ZMOD (p : ℤ) ^ 3]

/-- The arithmetic obstruction at the first power of p. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 5 < p →
  let e := fun x : ℤ => (x ^ p - x) / p
  let C := fun a : ℤ => ∑ x ∈ Ico 1 p, e x * e ((a * inv p x) % (p : ℤ))
  let A := ∑ x ∈ range p, |(x : ℤ) - inv p x|
  ¬ (p : ℤ) ∣ A + 1 - 2 * C (-1) - ∑ t ∈ Ico 1 p, C ((t : ℤ) + inv p t - 2)

theorem lift_once {p : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ)]) :
    a ^ p ≡ b ^ p [ZMOD (p : ℤ) ^ 2] := by
  rw [Int.modEq_iff_dvd, ← geom_sum₂_mul, sq]
  have d := Int.modEq_iff_dvd.mp h
  exact mul_dvd_mul (dvd_geom_sum₂_self d) d

theorem lift_twice {p : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD (p : ℤ)]) :
    a ^ (p ^ 2) ≡ b ^ (p ^ 2) [ZMOD (p : ℤ) ^ 3] := by
  rw [sq, pow_mul, pow_mul, Int.modEq_iff_dvd, ← geom_sum₂_mul]
  have d := Int.modEq_iff_dvd.mp (lift_once h)
  rw [show (p : ℤ) ^ 3 = p * (p : ℤ) ^ 2 by ring]
  exact mul_dvd_mul (dvd_geom_sum₂_self (Int.modEq_iff_dvd.mp (h.pow p))) d

theorem fermat {p : ℕ} (hp : p.Prime) (x : ℤ) : x ^ p ≡ x [ZMOD (p : ℤ)] := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, ZMod.pow_card]

theorem correction {p : ℕ} (hp : p.Prime) (x : ℤ) :
    ∃ r : ℤ, x ^ (p ^ 2) - x = (p : ℤ) * ((x ^ p - x) / p) + (p : ℤ) ^ 2 * r := by
  have h := lift_once (fermat hp x).symm
  rw [← pow_mul, ← sq] at h
  obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨r, ?_⟩
  rw [Int.mul_ediv_cancel' (Int.modEq_iff_dvd.mp (fermat hp x).symm), ← hr]
  ring

theorem quadratic {p : ℕ} (hp : p.Prime) (x y : ℤ) :
    let e := fun t : ℤ => (t ^ p - t) / p
    (x ^ (p ^ 2) - x) * (y ^ (p ^ 2) - y) ≡ (p : ℤ) ^ 2 * (e x * e y)
      [ZMOD (p : ℤ) ^ 3] := by
  intro e
  obtain ⟨r, hr⟩ := correction hp x
  obtain ⟨s, hs⟩ := correction hp y
  rw [hr, hs, Int.modEq_iff_dvd]
  refine ⟨-(e x * s + e y * r + p * r * s), ?_⟩
  dsimp only [e]
  ring

theorem exchange {p : ℕ} (hp : p.Prime) (a : ℤ) (ha : ¬ (p : ℤ) ∣ a)
    (F : ℤ → ℤ → ℤ) :
    (∑ x ∈ Ico 1 p, F x ((a * inv p x) % (p : ℤ))) =
    ∑ x ∈ Ico 1 p, F ((a * inv p x) % (p : ℤ)) x := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha' : (a : ZMod p) ≠ 0 := by
    intro h
    apply ha
    rw [← Int.modEq_zero_iff_dvd, ← ZMod.intCast_eq_intCast_iff]
    simpa using h
  let y := fun x : ℕ => ((a : ZMod p) * (x : ZMod p)⁻¹).val
  have yr (x : ℕ) : (y x : ℤ) = (a * inv p x) % (p : ℤ) := by
    rw [← ZMod.val_intCast]
    simp only [inv, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, y]
  have maps (x : ℕ) (hx : x ∈ Ico 1 p) : y x ∈ Ico 1 p := by
    obtain ⟨lo, hi⟩ := mem_Ico.mp hx
    refine mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr ?_, ZMod.val_lt _⟩
    have nx : (x : ZMod p) ≠ 0 := fun h => by
      have h' := ZMod.val_natCast_of_lt hi
      rw [h, ZMod.val_zero] at h'
      omega
    intro h
    have z := ZMod.natCast_zmod_val ((a : ZMod p) * (x : ZMod p)⁻¹)
    change (y x : ZMod p) = _ at z
    rw [h, Nat.cast_zero] at z
    exact mul_ne_zero ha' (inv_ne_zero nx) z.symm
  have twice (x : ℕ) (hx : x ∈ Ico 1 p) : y (y x) = x := by
    dsimp only [y]
    rw [ZMod.natCast_zmod_val, mul_inv, inv_inv, ← mul_assoc, mul_inv_cancel₀ ha',
      one_mul, ZMod.val_natCast_of_lt (mem_Ico.mp hx).2]
  refine sum_bij' (fun x _ => y x) (fun x _ => y x) maps maps twice twice ?_
  intro x hx
  rw [← yr, ← yr, twice x hx]

theorem elementary {p : ℕ} (hp : p.Prime) (x y a b : ℤ)
    (hxy : x * y ≡ a [ZMOD (p : ℤ)]) (hy : y ≡ a * b [ZMOD (p : ℤ)]) :
    let W := fun z : ℤ => z ^ (p ^ 2)
    let e := fun z : ℤ => (z ^ p - z) / p
    x * y ≡ W a - W a * ((W x - x) * W b) - (W y - y) * W x +
      (p : ℤ) ^ 2 * (e x * e y) [ZMOD (p : ℤ) ^ 3] := by
  intro W e
  have prod : W x * W y ≡ W a [ZMOD (p : ℤ) ^ 3] := by
    rw [show W x * W y = W (x*y) by dsimp [W]; ring]
    exact lift_twice hxy
  have lin : (W x - x) * W y ≡ W a * ((W x - x) * W b) [ZMOD (p : ℤ) ^ 3] := by
    have h := (lift_twice hy).mul_left (W x - x)
    rw [mul_pow a b] at h
    convert h using 1
    dsimp only [W]
    ring
  rw [show x * y = W x * W y - (W x - x) * W y - (W y - y) * W x +
      (W x - x) * (W y - y) by ring]
  exact ((prod.sub lin).sub Int.ModEq.rfl).add (quadratic hp x y)

theorem moment (p : ℕ) (hp : p.Prime) :
    let s := Ico 1 p
    let W := fun z : ℤ => z ^ (p ^ 2)
    let e := fun z : ℤ => (z ^ p - z) / p
    let C := fun a : ℤ => ∑ x ∈ s, e x * e ((a * inv p x) % (p : ℤ))
    let D := fun a : ℤ => ∑ x ∈ range p, (x : ℤ) * ((a * inv p x) % (p : ℤ))
    ∃ K : ℤ, ∀ a : ℤ, D a ≡ W a * K + (p : ℤ) ^ 2 * C a [ZMOD (p : ℤ) ^ 3] := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro s W e C D
  let G := fun x : ℕ => (W x - x) * W (inv p x)
  refine ⟨(s.card : ℤ) - 2 * ∑ x ∈ s, G x, ?_⟩
  intro a
  let y := fun x : ℕ => (a * inv p x) % (p : ℤ)
  have D' : D a = ∑ x ∈ s, (x : ℤ) * y x := by
    dsimp only [D, s, y]
    rw [sum_Ico_eq_sub _ hp.pos]
    simp
  rw [D']
  by_cases ha : (p : ℤ) ∣ a
  · have zero (x : ℕ) : y x = 0 := Int.emod_eq_zero_of_dvd (dvd_mul_of_dvd_left ha _)
    have hW : W a ≡ 0 [ZMOD (p : ℤ) ^ 3] := by
      simpa only [zero_pow (show p ^ 2 ≠ 0 by exact pow_ne_zero 2 hp.ne_zero)]
        using lift_twice (Int.modEq_zero_iff_dvd.mpr ha)
    have ze : e 0 = 0 := by simp [e, hp.ne_zero]
    have hC : C a = 0 := by
      change ∑ x ∈ s, e x * e (y x) = 0
      simp only [zero, ze, mul_zero, sum_const_zero]
    simp only [zero, mul_zero, sum_const_zero, hC, add_zero]
    simpa only [zero_mul] using (hW.mul_right ((s.card : ℤ) - 2 * ∑ x ∈ s, G x)).symm
  have hxy (x : ℕ) (hx : x ∈ s) : (x : ℤ) * y x ≡ a [ZMOD (p : ℤ)] := by
    refine ((Int.mod_modEq _ _).mul_left (x : ℤ)).trans ?_
    rw [← ZMod.intCast_eq_intCast_iff]
    obtain ⟨lo, hi⟩ := mem_Ico.mp hx
    have nx : (x : ZMod p) ≠ 0 := fun h => by
      have h' := ZMod.val_natCast_of_lt hi
      rw [h, ZMod.val_zero] at h'
      omega
    simp only [inv, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [mul_left_comm, mul_inv_cancel₀ nx, mul_one]
  have first : (∑ x ∈ s, (x : ℤ) * y x) ≡
      ∑ x ∈ s, (W a - W a * G x - (W (y x) - y x) * W x +
        (p : ℤ) ^ 2 * (e x * e (y x))) [ZMOD (p : ℤ) ^ 3] := by
    exact Int.ModEq.sum fun x hx => elementary hp x (y x) a (inv p x)
      (hxy x hx) (Int.mod_modEq _ _)
  have second : (∑ x ∈ s, (W (y x) - y x) * W x) ≡
      W a * ∑ x ∈ s, G x [ZMOD (p : ℤ) ^ 3] := by
    rw [mul_sum, ← exchange hp a ha (fun i j => (W i - i) * W j)]
    apply Int.ModEq.sum
    intro x _
    have h := (lift_twice (Int.mod_modEq (a * inv p x) (p : ℤ))).mul_left (W x - x)
    rw [mul_pow a] at h
    convert h using 1
    dsimp only [G, W]
    ring
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at first
  refine first.trans ?_
  have h := (Int.ModEq.refl ((s.card : ℤ) * W a - W a * ∑ x ∈ s, G x)).sub second
  refine (h.add_right ((p : ℤ) ^ 2 * C a)).trans ?_
  convert Int.ModEq.refl (W a * ((s.card : ℤ) - 2 * ∑ x ∈ s, G x) + (p : ℤ) ^ 2 * C a)
    using 1
  ring

theorem elementary_terms (p : ℕ) (hp : p.Prime) (hp5 : 5 < p) (A : ℤ) :
    (p : ℤ) ^ 2 * (A - (((p - 3) / 2 : ℕ) : ℤ)) - 2 * (∑ i ∈ range p, (i : ℤ)) ^ 2 ≡
      (p : ℤ) ^ 2 * (A + 1) [ZMOD (p : ℤ) ^ 3] := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have he : (((p - 3) / 2 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  have hp' : (p : ℤ) = 2 * k + 1 := by omega
  have hS : (∑ i ∈ range p, (i : ℤ)) = (p : ℤ) * k := by
    have h : (∑ i ∈ range p, i) = p * k := by
      have hh := sum_range_id_mul_two p
      rw [show p - 1 = k * 2 by omega, ← mul_assoc] at hh
      omega
    rw [← Nat.cast_sum, h, Nat.cast_mul]
  rw [Int.modEq_iff_dvd, he, hS]
  refine ⟨k, ?_⟩
  rw [hp']
  ring

theorem collapse {p K A U V L B : ℤ} (hL : L ≡ 2*p + 2 [ZMOD p ^ 3]) :
    p ^ 2 * (A + 1) + 2*p*(1*K + p ^ 2*U) -
      (2*((-1)*K + p ^ 2*V) + (L*K + p ^ 2*B)) ≡
      p ^ 2*(A + 1 - 2*V - B) [ZMOD p ^ 3] := by
  refine ((Int.ModEq.refl _).sub ((hL.mul_right K).add_right (p ^ 2 * B) |>.add_left
    (2*((-1)*K + p ^ 2*V)))).trans ?_
  rw [Int.modEq_iff_dvd]
  refine ⟨-2 * U, ?_⟩
  ring

theorem main : H1 → H2 → OMA.R_mo_338748_R1.H3 := by
  intro hj hc p hp hp5
  specialize hj p hp hp5
  specialize hc p hp hp5
  let e := fun x : ℤ => (x ^ p - x) / p
  let C := fun a : ℤ => ∑ x ∈ Ico 1 p, e x * e ((a * inv p x) % (p : ℤ))
  let D := fun a : ℤ => ∑ x ∈ range p, (x : ℤ) * ((a * inv p x) % (p : ℤ))
  let A := ∑ x ∈ range p, |(x : ℤ) - inv p x|
  let M := ∑ x ∈ range p, (x : ℤ) * inv p x
  let a := fun t : ℕ => (t : ℤ) + inv p t - 2
  obtain ⟨K, hK⟩ := moment p hp
  have hM : M = D 1 := by
    unfold M D
    apply sum_congr rfl
    intro x _
    rw [one_mul, Int.emod_eq_of_lt (by positivity)
      (by let _ : Fact p.Prime := ⟨hp⟩; exact_mod_cast ZMod.val_lt ((x : ZMod p)⁻¹))]
  have pos : D 1 ≡ (1 : ℤ) ^ (p ^ 2) * K + (p : ℤ) ^ 2 * C 1 [ZMOD (p : ℤ) ^ 3] := hK 1
  have neg : D (-1) ≡ (-1 : ℤ) ^ (p ^ 2) * K + (p : ℤ) ^ 2 * C (-1) [ZMOD (p : ℤ) ^ 3] := hK (-1)
  rw [one_pow, ← hM] at pos
  rw [((hp.odd_of_ne_two (by omega)).pow : Odd (p ^ 2)).neg_one_pow] at neg
  have hs : (∑ t ∈ Ico 1 p, D (a t)) ≡
      (∑ t ∈ Ico 1 p, (a t) ^ (p ^ 2)) * K +
      (p : ℤ) ^ 2 * ∑ t ∈ Ico 1 p, C (a t) [ZMOD (p : ℤ) ^ 3] := by
    rw [sum_mul, mul_sum, ← sum_add_distrib]
    exact Int.ModEq.sum fun t _ => hK (a t)
  intro _ _ _ _ _ _ h
  have h₀ := ((elementary_terms p hp hp5 A).add (pos.mul_left (2 * p))).sub
    ((neg.mul_left 2).add hs)
  have hw := h₀.trans (collapse hj)
  have hbad := hw.dvd_iff.mp h
  rw [show (p : ℤ) ^ 3 = (p : ℤ) ^ 2 * p by ring] at hbad
  have hp0 : (p : ℤ) ≠ 0 := by omega
  exact hc ((mul_dvd_mul_iff_left (pow_ne_zero 2 hp0)).mp hbad)

end OMA.R_mo_338748_R1_H3_R1
