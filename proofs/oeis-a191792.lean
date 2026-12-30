import OMAStatements.S_oeis_a191792

namespace A191792
noncomputable section
open PowerSeries OMA.S_oeis_a191792

lemma ec (n : ℕ) : coeff n excSeries = (excursions n).length := by simp [excSeries,wordSeries]

lemma pc (n : ℕ) : coeff n prefixSeries = (prefixes n).length := by simp [prefixSeries,wordSeries]

lemma jc (n : ℕ) (l r : ℕ → List Word) (j : Word → Word → Word) :
    ((joinWords n (l ·) (r ·) j).length : ℚ) = coeff n (wordSeries l * wordSeries r) := by
  have : (joinWords n (l ·) (r ·) j).length = ∑ i : Fin (n+1), (l i).length * (r (n-i)).length := by
    simp [joinWords, List.length_flatMap, Fin.sum_univ_def, List.product]
  rw [this, Nat.cast_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
  simp [wordSeries]

lemma lc (n : ℕ) : ((longTail n fun i => excursions i).length : ℚ) = coeff n ((excSeries-1)*excSeries) := by
  refine (jc n (fun i => if i = 0 then [] else excursions i) excursions _).trans ?_
  congr 2; ext (_|n)
  · have : excursions 0 = [[]] := by rw [excursions]; rfl
    rw [map_sub, ec, this]; simp [wordSeries]
  · simp [wordSeries, ec]

lemma he : excSeries = (1+X^2) + X^2*(excSeries-1)*(1+X^2)*excSeries := by
  calc _ = (1+X^2) + X^2*((excSeries-1)*excSeries) + X^4*((excSeries-1)*excSeries) := by
        ext n
        simp only [map_add, coeff_X_pow_mul', coeff_one, coeff_X_pow, ec]
        rw [excursions]
        simp only [List.length_append, Nat.cast_add]
        split_ifs <;> simp_all [lc]
    _ = _ := by ring

lemma hp : prefixSeries = excSeries + X*excSeries*prefixSeries := by
  ext (_|n) <;> rw [mul_assoc, map_add, pc, ec, prefixes] <;> simp only [List.length_append, Nat.cast_add]
  · simp [coeff_zero_X_mul]
  · simp only [dif_pos (Nat.le_add_left 1 n), Nat.add_one_sub_one, coeff_succ_X_mul]
    congr 1
    exact jc n excursions prefixes _

abbrev D := derivative ℚ

lemma fo {f : ℚ⟦X⟧} (A B S : Polynomial ℚ) (ha : A ≠ 0) (hs : S ≠ 0) (h : A * D f + B * f = S) : DFinite f := by
  have hd := congr(D $h)
  simp only [map_add, Derivation.leibniz, smul_eq_mul, derivative_coe] at hd
  refine ⟨2, ![S * B.derivative - S.derivative * B, S * (A.derivative + B) - S.derivative * A, S * A], mul_ne_zero hs ha, ?_⟩
  simp [Fin.sum_univ_succ]
  linear_combination (S : ℚ⟦X⟧) * hd - (S.derivative : ℚ⟦X⟧) * h

abbrev G := prefixSeries

lemma ode : X*(1-2*X^2-5*X^4-2*X^6+X^8)*D G + (1-2*X-2*X^2-4*X^3-5*X^4+4*X^5-2*X^6+2*X^7+X^8)*G
    = 1+2*X^2-2*X^4-X^6 := by
  let B : ℚ⟦X⟧ := 1-2*X+X^2-2*X^3+X^4
  let E := B+4*X*(1+X^2)
  let Y := 1+2*X*G
  let t := 1+X*G
  have hQ : B * Y^2 = E := by
    linear_combination 4*X*(t^2*he + (t - X^2*(1+X^2)*(excSeries*t+G-t))*hp)
  have hd := congr(D $hQ)
  simp only [Derivation.leibniz, smul_eq_mul, derivative_pow] at hd
  norm_num at hd
  have hl : 2*B*E*D Y = (B*D E-D B*E)*Y := by
    linear_combination B*Y*hd - (D B*Y+2*B*D Y)*hQ
  simp [E,B,Y,←map_ofNat C] at hl
  simp only [map_ofNat] at hl
  apply mul_left_cancel₀ (a := (4:ℚ⟦X⟧)) fun h => by
    simpa [map_ofNat] using congr(constantCoeff $h)
  linear_combination hl

lemma df : DFinite G := by
  let z := (Polynomial.X : Polynomial ℚ)
  refine fo (z*(1-2*z^2-5*z^4-2*z^6+z^8)) (1-2*z-2*z^2-4*z^3-5*z^4+4*z^5-2*z^6+2*z^7+z^8)
    (1+2*z^2-2*z^4-z^6) (fun h => ?_) (fun h => ?_) ?_
  all_goals try have := congr(Polynomial.eval 2 $h); norm_num [z] at this
  · have c (n : ℕ) [n.AtLeastTwo] : ((OfNat.ofNat n : Polynomial ℚ) : ℚ⟦X⟧) = OfNat.ofNat n :=
      map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) n
    simpa [z, c] using ode

end
end A191792

open A191792 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a191792.main :=
  ⟨df,fun | m+8,_ => by
             simp only [OMA.S_oeis_a191792.a, ← pc]
             have hc := congr(coeff (m+8) $ode)
             cases m <;> simp [←map_ofNat C,add_mul,sub_mul,mul_assoc,coeff_C_mul,
               coeff_derivative,coeff_X_pow_mul',add_assoc] at hc ⊢ <;> linarith⟩
