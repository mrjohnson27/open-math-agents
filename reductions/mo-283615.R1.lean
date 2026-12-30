import OMAStatements.S_mo_283615

-- Reduction mo-283615.R1, even binary digits of algebraic irrationals
-- Source: https://mathoverflow.net/questions/283615
-- Credit: @Aranduil

namespace OMA.R_mo_283615_R1

open Polynomial Filter OMA.S_mo_283615

/-- Arithmetic target. The two polynomials are fixed, but no compatibility
between the choices at successive depths is required. Each test at depth n
uses only rational arithmetic and a finite search through integer pairs. -/
def H1 : Prop :=
  ∃ P Q : ℚ[X], (∀ r : ℚ, P.eval r ≠ 0) ∧ (∀ r : ℚ, Q.eval r ≠ 0) ∧
    ∀ N : ℕ, ∃ n ≥ N, ∃ a b : ℕ, a < 2^(2*n) ∧ b < 2^n ∧
      P.eval ((a : ℚ) / 2^(2*n)) * P.eval (((a : ℚ)+1) / 2^(2*n)) < 0 ∧
      Q.eval ((b : ℚ) / 2^n) * Q.eval (((b : ℚ)+1) / 2^n) < 0 ∧
      ∀ k < n, a / 2^(2*n - 2*(k+1)) % 2 = b / 2^(n - (k+1)) % 2

/-- Analytic target. Inversion of the binary digit formula on the unit interval. -/
def H2 : Prop :=
  ∀ y : ℝ, 0 < y → y < 1 →
    HasSum (fun k : ℕ => (binDigit y (k+1) : ℝ) / 2^(k+1)) y

lemma cell_root {P : ℚ[X]} {a n : ℕ} (ha : a < 2^n)
    (hs : P.eval ((a : ℚ) / 2^n) * P.eval (((a : ℚ)+1) / 2^n) < 0) :
    ∃ x : ℝ, 0 < x ∧ x < 1 ∧ aeval x P = 0 ∧ ⌊(2:ℝ)^n*x⌋₊ = a := by
  let u := (a : ℝ) / 2^n
  let v := ((a : ℝ)+1) / 2^n
  have huv : u < v := by
    unfold u v
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hc : aeval u P * aeval v P < 0 := by
    have hc' := (Rat.cast_lt (K := ℝ)).mpr hs
    rw [Rat.cast_mul, Rat.cast_zero] at hc'
    change algebraMap ℚ ℝ _ * algebraMap ℚ ℝ _ < 0 at hc'
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval,
        ← aeval_algebraMap_apply_eq_algebraMap_eval] at hc'
    simpa [u,v] using hc'
  have hex : ∃ x ∈ Set.Ioo u v, aeval x P = 0 := by
    rcases mul_neg_iff.mp hc with h | h
    · exact intermediate_value_Ioo' huv.le P.continuous_aeval.continuousOn ⟨h.2,h.1⟩
    · exact intermediate_value_Ioo huv.le P.continuous_aeval.continuousOn ⟨h.1,h.2⟩
  obtain ⟨x, ⟨hx, hx'⟩, h⟩ := hex
  have pos : 0 < x := lt_of_le_of_lt (by unfold u; positivity) hx
  have htop : v ≤ 1 := by
    apply (div_le_one (by positivity : 0 < (2:ℝ)^n)).mpr
    exact_mod_cast (show a+1 ≤ 2^n from ha)
  refine ⟨x, pos, hx'.trans_le htop, h, (Nat.floor_eq_iff (by positivity)).mpr ?_⟩
  rw [mul_comm]
  exact ⟨((div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp hx).le,
    (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp hx'⟩

lemma digit_prefix {x : ℝ} {a n k : ℕ} (h : ⌊(2:ℝ)^n*x⌋₊ = a) (hk : k ≤ n) :
    binDigit x k = a / 2^(n-k) % 2 := by
  unfold binDigit
  rw [← h, ← Nat.floor_div_natCast, Nat.cast_pow, Nat.cast_ofNat,
    show (2:ℝ)^n * x / 2^(n-k) = 2^k * x by
      apply (div_eq_iff (by positivity : (2:ℝ)^(n-k) ≠ 0)).mpr
      rw [mul_right_comm, ← pow_add, Nat.add_sub_of_le hk]]

lemma roots_finite (P : ℚ[X]) (h : ∀ r : ℚ, P.eval r ≠ 0) :
    {x : ℝ | 0 < x ∧ x < 1 ∧ aeval x P = 0}.Finite := by
  have hp : P ≠ 0 := fun he => h 0 (by rw [he, eval_zero])
  refine (finite_setOfPred_isRoot (map_ne_zero (f := algebraMap ℚ ℝ) hp)).subset ?_
  intro x hx
  exact (eval_map_algebraMap P x).trans hx.2.2

lemma root_irrational {P : ℚ[X]} (h : ∀ r : ℚ, P.eval r ≠ 0)
    {x : ℝ} (hx : aeval x P = 0) : IsAlgebraic ℚ x ∧ Irrational x := by
  refine ⟨⟨P, fun he => h 0 (by rw [he, eval_zero]), hx⟩, ?_⟩
  rintro ⟨r,rfl⟩
  change aeval (algebraMap ℚ ℝ r) P = 0 at hx
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at hx
  exact h r ((map_eq_zero_iff _ (algebraMap ℚ ℝ).injective).mp hx)

/-- If no pair works, one finite depth would already exclude every pair. -/
lemma choose_pair {S : Set (ℝ × ℝ)} (hs : S.Finite)
    (h : ∀ n : ℕ, ∃ z ∈ S, ∀ k < n, binDigit z.1 (2*(k+1)) = binDigit z.2 (k+1)) :
    ∃ z ∈ S, ∀ k : ℕ, binDigit z.1 (2*(k+1)) = binDigit z.2 (k+1) := by
  by_contra! hbad
  have ht : ∀ᶠ n : ℕ in atTop, ∀ z ∈ S, ∃ k < n,
      binDigit z.1 (2*(k+1)) ≠ binDigit z.2 (k+1) := by
    apply hs.eventually_all.mpr
    intro z hz
    obtain ⟨k,hk⟩ := hbad z hz
    filter_upwards [eventually_gt_atTop k] with n hn
    exact ⟨k,hn,hk⟩
  obtain ⟨n,hn⟩ := ht.exists
  obtain ⟨z,hz,hk⟩ := h n
  obtain ⟨k,hkn,hne⟩ := hn z hz
  exact hne (hk k hkn)

theorem main : H1 → H2 → type_of% @OMA.S_mo_283615.main := by
  rintro ⟨P,Q,hp,hq,h⟩ hsum
  obtain ⟨⟨x,y⟩, ⟨⟨hx,hx',hpx⟩, ⟨hy,hy',hqy⟩⟩, hd⟩ :=
    choose_pair ((roots_finite P hp).prod (roots_finite Q hq)) (by
      intro N
      obtain ⟨n, hn, a,b,ha,hb,hsa,hsb,hk⟩ := h N
      obtain ⟨u,hu,hu',hpu,hfa⟩ := cell_root ha hsa
      obtain ⟨v,hv,hv',hqv,hfb⟩ := cell_root hb hsb
      refine ⟨(u,v), ⟨⟨hu,hu',hpu⟩, ⟨hv,hv',hqv⟩⟩, ?_⟩
      intro k hkN
      have hkn := hkN.trans_le hn
      exact (digit_prefix hfa (show 2*(k+1) ≤ 2*n by omega)).trans
        ((hk k hkn).trans (digit_prefix hfb hkn).symm))
  have he : evenDigitNumber x = y := by
    change ∀ k : ℕ, binDigit x (2*(k+1)) = binDigit y (k+1) at hd
    unfold evenDigitNumber
    simp_rw [hd]
    exact (hsum y hy hy').tsum_eq
  exact ⟨x,hx,hx',(root_irrational hp hpx).1,(root_irrational hp hpx).2,
    he.symm ▸ (root_irrational hq hqy)⟩

end OMA.R_mo_283615_R1
