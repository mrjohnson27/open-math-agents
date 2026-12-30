import OMAReductions.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-
# Erdős Problem 78 (`li_strongly_explicit...R1.H1.R1.H1`): 3-way Split of High-Rate `AdvSRCond`

Splits `OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1`
(high-rate `0.98` adversarial source-resistant condenser) into:

- `H1`: Polynomial-time closure toolkit (`CohenPT` combinators, bounded iteration, `ℕ` arithmetic).
- `H2`: Given `H1`, 7-row constant-rate adversarial source-resistant condenser (`AdvSRCond`, CZ14).
- `H3`: Given `H1`, Zuckerman's high-rate (`0.98`) seeded condenser (`zuc_exists_general`).

`theorem main` composes `H2` and `H3` into the `7 * D`-row `0.98`-rate adversarial
source-resistant condenser.
-/

namespace OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open Filter Finset ComplexityTheory BitstringEncoding Computability

/-- Polynomial-time closure toolkit: combinators, bounded iteration, and arithmetic on `ℕ`. -/
def H1 : Prop :=
  (∀ {A B C : Type} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C],
    IsPolyTime (id : A → A) ∧ (∀ c : B, IsPolyTime fun _ : A => c) ∧
    IsPolyTime (@Prod.fst A B) ∧ IsPolyTime (@Prod.snd A B) ∧
    (∀ {g : B → C} {f : A → B}, IsPolyTime g → IsPolyTime f → IsPolyTime (g ∘ f)) ∧
    (∀ {f : A → B} {g : A → C}, IsPolyTime f → IsPolyTime g → IsPolyTime fun x => (f x, g x)) ∧
    (∀ {b : A → Bool} {f g : A → B}, IsPolyTime b → IsPolyTime f → IsPolyTime g → IsPolyTime fun x => if b x then f x else g x) ∧
    (∀ (l : A → ℕ) (p : A × ℕ × ℕ → ℕ), IsPolyTime l → IsPolyTime p →
      IsPolyTime fun s : A × ℕ × ℕ =>
        (fun t : A × ℕ × ℕ => (t.1, t.2.1 + 1, p t % 2 ^ (((bitEncode t.1).length + 1) ^ 2 + 2)))^[min (l s.1) (bitEncode s.1).length - s.2.1] s)) ∧
  IsPolyTime fun p : ℕ × ℕ =>
    (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)

/-- 7-row constant-rate adversarial source-resistant condenser (`AdvSRCond`), given the toolkit. -/
def H2 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f : X → Y) := IsPolyTime f
  let L {X} [BitstringEncoding X] (x : X) := (bitEncode x).length
  let F := Finset ℕ; let R := range; let N4 := ℕ × ℕ × ℕ × ℕ; let N2 := ℕ × ℕ
  ((∀ {A B C} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C], let K := A × N2
    P (id : A → A) ∧ (∀ c : B, P fun _ : A => c) ∧ P (@Prod.fst A B) ∧ P (@Prod.snd A B) ∧
    (∀ {g : B → C} {f : A → B}, P g → P f → P (g ∘ f)) ∧
    (∀ {f : A → B} {g : A → C}, P f → P g → P fun x => (f x, g x)) ∧
    (∀ {b : A → Bool} {f g : A → B}, P b → P f → P g → P fun x => if b x then f x else g x) ∧
    (∀ (l : A → ℕ) (p : K → ℕ), P l → P p → P fun s : K => (fun t : K => (t.1, t.2.1 + 1, p t % 2 ^ ((L t.1 + 1) ^ 2 + 2)))^[min (l s.1) (L s.1) - s.2.1] s)) ∧
  P fun p : N2 => (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)) →
  ∃ ca cm ck ce, 1 ≤ ca ∧ 1 ≤ cm ∧ 2 ≤ ck ∧ 1 ≤ ce ∧
    ∃ (ln : ℕ → ℕ) (cd : N4 → ℕ), P ln ∧ P cd ∧
      ∀ᶠ n in atTop,
        let m := (ln (2 ^ n)).size - 1
        (n / cm ≤ m ∧ m ≤ n) ∧
        (∀ x < 2 ^ n, ∀ α < 2 ^ (n / ca), ∀ j < 7, cd (2 ^ n, x, α, j) < 2 ^ m) ∧
        ∀ α α', α < 2 ^ (n / ca) → α' < 2 ^ (n / ca) → α ≠ α' →
          ∀ f : ℕ → ℕ, (∀ x < 2 ^ n, f x < 2 ^ n) →
            ∃ (Q : F) (S : ℕ → F) (r : ℕ → Fin 7),
              (∀ q ∈ Q, S q ⊆ R (2 ^ n)) ∧
              (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → Disjoint (S a) (S b)) ∧
              2 ^ (n / ce) * (R (2 ^ n) \ Q.biUnion S).card ≤ 2 ^ n ∧
              ∀ q ∈ Q, ∀ z' z,
                2 ^ (m / ck) * ((S q).filter fun x => cd (2 ^ n, x, α, (r q).val) = z ∧ cd (2 ^ n, f x, α', (r q).val) = z').card ≤
                ((S q).filter fun x => cd (2 ^ n, f x, α', (r q).val) = z').card

/-- Zuckerman's high-rate (`0.98`) seeded condenser (`zuc_exists_general`), given the toolkit. -/
def H3 : Prop :=
  let P {X Y} [BitstringEncoding X] [BitstringEncoding Y] (f : X → Y) := IsPolyTime f
  let L {X} [BitstringEncoding X] (x : X) := (bitEncode x).length
  let F := Finset ℕ; let N3 := ℕ × ℕ × ℕ; let N2 := ℕ × ℕ
  ((∀ {A B C} [BitstringEncoding A] [BitstringEncoding B] [BitstringEncoding C], let K := A × N2
    P (id : A → A) ∧ (∀ c : B, P fun _ : A => c) ∧ P (@Prod.fst A B) ∧ P (@Prod.snd A B) ∧
    (∀ {g : B → C} {f : A → B}, P g → P f → P (g ∘ f)) ∧
    (∀ {f : A → B} {g : A → C}, P f → P g → P fun x => (f x, g x)) ∧
    (∀ {b : A → Bool} {f g : A → B}, P b → P f → P g → P fun x => if b x then f x else g x) ∧
    (∀ (l : A → ℕ) (p : K → ℕ), P l → P p → P fun s : K => (fun t : K => (t.1, t.2.1 + 1, p t % 2 ^ ((L t.1 + 1) ^ 2 + 2)))^[min (l s.1) (L s.1) - s.2.1] s)) ∧
  P fun p : N2 => (p.1 + p.2, p.1 - p.2, p.1 * p.2, p.1 / p.2, p.1 % p.2, p.1.size, decide (p.1 < p.2), decide (p.1 = p.2), p.1.testBit p.2)) →
  ∀ bi, 2 ≤ bi →
    ∃ D cm ce, 1 ≤ D ∧ 1 ≤ cm ∧ 1 ≤ ce ∧
      ∃ (ln : ℕ → ℕ) (zuc : N3 → ℕ), P ln ∧ P zuc ∧
        ∀ᶠ n in atTop,
          let m := (ln (2 ^ n)).size - 1
          (n / cm ≤ m ∧ m ≤ n) ∧
          (∀ x < 2 ^ n, ∀ j < D, zuc (2 ^ n, x, j) < 2 ^ m) ∧
          ∀ (T : F) (π : ℕ → ℕ), (∀ x ∈ T, π x < 2 ^ n) →
            (∀ y, 2 ^ (n / bi) * (T.filter fun x => π x = y).card ≤ T.card) →
            ∃ (G : F) (ρ : ℕ → Fin D),
              G ⊆ T ∧ 2 ^ (n / ce) * (T \ G).card ≤ T.card ∧
              ∀ (j : Fin D) (z : ℕ),
                2 ^ (98 * m / 100) * (G.filter fun x => ρ x = j ∧ zuc (2 ^ n, π x, j.val) = z).card ≤
                (G.filter fun x => ρ x = j).card

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 h3
  have encodePosNum_eq_bits : ∀ p : PosNum, encodePosNum p = Nat.bits (p : ℕ) := fun p => by
    induction p with
    | one => simp [encodePosNum]
    | bit1 p ih => rw [encodePosNum, ih, PosNum.cast_bit1, ← two_mul, Nat.bit1_bits]
    | bit0 p ih => rw [encodePosNum, ih, PosNum.cast_bit0, ← two_mul, Nat.bit0_bits _ (PosNum.to_nat_pos p).ne']
  have encodeNat_eq_bits : ∀ n : ℕ, encodeNat n = Nat.bits n := fun n => by
    rw [encodeNat, ← Num.to_of_nat n]
    cases h : (n : Num) with
    | zero => simp [encodeNum]
    | pos p => simpa [encodeNum] using encodePosNum_eq_bits p
  have bitLen_nat : ∀ n : ℕ, (bitEncode n).length = Nat.size n := fun n => by
    show (Computability.encodeNat n).length = _
    rw [encodeNat_eq_bits, Nat.size_eq_bits_len]
  have bitLen_pair : ∀ {α β : Type} [BitstringEncoding α] [BitstringEncoding β] (a : α) (b : β),
      (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := fun a b => by
    show (delimit (bitEncode a) ++ bitEncode b).length = _
    simp [length_delimit]
  -- Basic PT combinators from `h1`
  have hcomp := fun {X Y Z : Type} [BitstringEncoding X] [BitstringEncoding Y] [BitstringEncoding Z]
      {g : Y → Z} {h : X → Y} (hg : IsPolyTime g) (hh : IsPolyTime h) =>
    (h1.1 (A := X) (B := Y) (C := Z)).2.2.2.2.1 hg hh
  have hpair := fun {X Y Z : Type} [BitstringEncoding X] [BitstringEncoding Y] [BitstringEncoding Z]
      {g : X → Y} {h : X → Z} (hg : IsPolyTime g) (hh : IsPolyTime h) =>
    (h1.1 (A := X) (B := Y) (C := Z)).2.2.2.2.2.1 hg hh
  have hite := fun {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y]
      {b : X → Bool} {g h : X → Y} (hb : IsPolyTime b) (hg : IsPolyTime g) (hh : IsPolyTime h) =>
    (h1.1 (A := X) (B := Y) (C := Y)).2.2.2.2.2.2.1 hb hg hh
  have hfst := fun {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y] =>
    (h1.1 (A := X) (B := Y) (C := Y)).2.2.1
  have hsnd := fun {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y] =>
    (h1.1 (A := X) (B := Y) (C := Y)).2.2.2.1
  have hconst := fun {X Y : Type} [BitstringEncoding X] [BitstringEncoding Y] (c : Y) =>
    (h1.1 (A := X) (B := Y) (C := Y)).2.1 c
  have hid := fun {X : Type} [BitstringEncoding X] =>
    (h1.1 (A := X) (B := X) (C := X)).1
  have hmul : IsPolyTime (fun p : ℕ × ℕ => p.1 * p.2) := hcomp hfst (hcomp hsnd (hcomp hsnd h1.2))
  have pt_pow2_of_le_len : ∀ {A : Type} [BitstringEncoding A] {f : A → ℕ},
      IsPolyTime f → (∀ x, f x ≤ (bitEncode x).length) → IsPolyTime (fun x : A => 2 ^ f x) := by
    intro A _ f hf hle
    have hstep_fn : IsPolyTime (fun t : A × ℕ × ℕ => 2 * t.2.2) :=
      hcomp (g := fun p : ℕ × ℕ => p.1 * p.2) hmul (hpair (hconst 2) (hcomp hsnd hsnd))
    have hiter := (h1.1 (A := A) (B := ℕ) (C := ℕ)).2.2.2.2.2.2.2 f (fun t => 2 * t.2.2) hf hstep_fn
    have hinit : IsPolyTime (fun x : A => (x, (0 : ℕ), (1 : ℕ))) :=
      hpair hid (hpair (hconst 0) (hconst 1))
    have hfull := hcomp (hcomp (hsnd (X := ℕ) (Y := ℕ)) (hsnd (X := A) (Y := ℕ × ℕ))) (hcomp hiter hinit)
    have heq : ((Prod.snd ∘ Prod.snd) ∘ ((fun s : A × ℕ × ℕ =>
        (fun t : A × ℕ × ℕ => (t.1, t.2.1 + 1, (2 * t.2.2) % 2 ^ (((bitEncode t.1).length + 1) ^ 2 + 2)))^[
          min (f s.1) (bitEncode s.1).length - s.2.1] s) ∘ fun x : A => (x, (0 : ℕ), (1 : ℕ)))) =
        (fun x : A => 2 ^ f x) := by
      funext x
      simp only [Function.comp_apply]
      have hmin : min (f x) (bitEncode x).length - 0 = f x := by
        rw [Nat.sub_zero, Nat.min_eq_left (hle x)]
      rw [hmin]
      have hind : ∀ k ≤ f x,
          ((fun t : A × ℕ × ℕ => (t.1, t.2.1 + 1, (2 * t.2.2) % 2 ^ (((bitEncode t.1).length + 1) ^ 2 + 2)))^[k]
            (x, 0, 1)) = (x, k, 2 ^ k) := by
        intro k hk
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hk)]
          have hlt : 2 * 2 ^ k < 2 ^ (((bitEncode x).length + 1) ^ 2 + 2) := by
            rw [← pow_succ']
            refine Nat.pow_lt_pow_right (by decide) ?_
            have h1' : k + 1 ≤ (bitEncode x).length := hk.trans (hle x)
            nlinarith
          rw [← pow_succ'] at hlt ⊢
          rw [Nat.mod_eq_of_lt hlt]
      rw [hind (f x) le_rfl]
    rwa [← heq]
  obtain ⟨c_a, c_m1, c_k, c_e1, hca, hcm1, hck, hce1, advLen, advCond, hadvL_pt, hadvC_pt, hev_adv⟩ := h2 h1
  obtain ⟨D, c_m2, c_e2, hD, hcm2, hce2, zucLen, zuc, hzucL_pt, hzuc_pt, hev_zuc⟩ := h3 h1 c_k hck
  have hsub : IsPolyTime (fun p : ℕ × ℕ => p.1 - p.2) := hcomp hfst (hcomp hsnd h1.2)
  have hdiv : IsPolyTime (fun p : ℕ × ℕ => p.1 / p.2) := hcomp hfst (hcomp hsnd (hcomp hsnd (hcomp hsnd h1.2)))
  have hmod : IsPolyTime (fun p : ℕ × ℕ => p.1 % p.2) := hcomp hfst (hcomp hsnd (hcomp hsnd (hcomp hsnd (hcomp hsnd h1.2))))
  have hsize : IsPolyTime (fun n : ℕ => n.size) := by
    have hs1 := hcomp hsnd h1.2
    have hs2 := hcomp hsnd hs1
    have hs3 := hcomp hsnd hs2
    have hs4 := hcomp hsnd hs3
    have hs5 := hcomp hsnd hs4
    have hs6 := hcomp hfst hs5
    have hs7 := hcomp hs6 (hpair hid (hconst 0))
    exact hs7
  have hlt : IsPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
    hcomp hfst (hcomp hsnd (hcomp hsnd (hcomp hsnd (hcomp hsnd (hcomp hsnd (hcomp hsnd h1.2))))))
  let m_r_of : ℕ → ℕ := fun u => min ((advLen u).size - 1) (u.size - 1)
  have hmr_pt : IsPolyTime m_r_of := by
    have hA : IsPolyTime (fun u : ℕ => (advLen u).size - 1) := hcomp hsub (hpair (hcomp hsize hadvL_pt) (hconst 1))
    have hB : IsPolyTime (fun u : ℕ => u.size - 1) := hcomp hsub (hpair hsize (hconst 1))
    have hmin_eq : m_r_of = fun u => if decide ((advLen u).size - 1 < u.size - 1) then (advLen u).size - 1 else u.size - 1 := by
      funext u; dsimp only [m_r_of]; split_ifs with h
      · exact Nat.min_eq_left (Nat.le_of_lt (of_decide_eq_true h))
      · exact Nat.min_eq_right (Nat.le_of_not_lt (of_decide_eq_false (Bool.eq_false_iff.mpr h)))
    rw [hmin_eq]
    exact hite (hcomp hlt (hpair hA hB)) hA hB
  have hpow_mr_nat : IsPolyTime (fun u : ℕ => 2 ^ m_r_of u) :=
    pt_pow2_of_le_len hmr_pt (fun u => by
      rw [bitLen_nat]; exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _))
  let len_comb : ℕ → ℕ := fun u => zucLen (2 ^ m_r_of u)
  let cond_comb : ℕ × ℕ × ℕ × ℕ → ℕ := fun p =>
    zuc (2 ^ m_r_of p.1, advCond (p.1, p.2.1, p.2.2.1, p.2.2.2 / D), p.2.2.2 % D)
  have hlen_pt : IsPolyTime len_comb := hcomp hzucL_pt hpow_mr_nat
  have hcond_pt : IsPolyTime cond_comb := by
    have hp1 : IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.1) := hfst
    have hp2 : IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.1) := hcomp hfst hsnd
    have hp3 : IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.1) := hcomp hfst (hcomp hsnd hsnd)
    have hp4 : IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2) := hcomp hsnd (hcomp hsnd hsnd)
    have hpow_mr_p : IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => 2 ^ m_r_of p.1) :=
      pt_pow2_of_le_len (hcomp hmr_pt hp1) (fun p => by
        rw [bitLen_pair, bitLen_nat]
        have hle1 : m_r_of p.1 ≤ p.1.size := (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
        omega)
    have hj_div : IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 / D) := hcomp hdiv (hpair hp4 (hconst D))
    have hj_mod : IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => p.2.2.2 % D) := hcomp hmod (hpair hp4 (hconst D))
    have hadv_call : IsPolyTime (fun p : ℕ × ℕ × ℕ × ℕ => advCond (p.1, p.2.1, p.2.2.1, p.2.2.2 / D)) :=
      hcomp hadvC_pt (hpair hp1 (hpair hp2 (hpair hp3 hj_div)))
    exact hcomp hzuc_pt (hpair hpow_mr_p (hpair hadv_call hj_mod))
  -- Choose final constants
  let D_tot := 7 * D
  let c_m := c_m1 * c_m2
  let c_e := 2 * (c_e1 + c_m1 * c_e2 + 2)
  refine ⟨D_tot, c_a, c_m, c_e, by dsimp only [D_tot]; omega, hca,
    Nat.mul_pos hcm1 hcm2, by dsimp only [c_e]; omega,
    len_comb, cond_comb, hlen_pt, hcond_pt, ?_⟩
  rw [Filter.eventually_atTop] at hev_adv hev_zuc ⊢
  obtain ⟨N_adv, hN_adv⟩ := hev_adv
  obtain ⟨N_zuc, hN_zuc⟩ := hev_zuc
  refine ⟨max N_adv (max (c_m1 * (N_zuc + 1)) (4 * c_m1 * c_e2 + 4 * c_e1 + 16)), fun n hn => ?_⟩
  have hn_adv : N_adv ≤ n := (le_max_left _ _).trans hn
  have hn_z : c_m1 * (N_zuc + 1) ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_big : 4 * c_m1 * c_e2 + 4 * c_e1 + 16 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  obtain ⟨⟨hmr_lb, hmr_ub⟩, hadv_lt, hadv_sec⟩ := hN_adv n hn_adv
  set m_r := (advLen (2 ^ n)).size - 1
  have hmr_eq : m_r_of (2 ^ n) = m_r := by
    dsimp only [m_r_of]
    have hsz : (2 ^ n).size - 1 = n := by rw [Nat.size_pow]; omega
    rw [hsz, Nat.min_eq_left hmr_ub]
  have hmr_ge_Nzuc : N_zuc ≤ m_r := by
    have h1 : N_zuc + 1 ≤ n / c_m1 :=
      (Nat.le_div_iff_mul_le hcm1).mpr (by rw [mul_comm]; exact hn_z)
    omega
  obtain ⟨⟨hm_lb, hm_ub⟩, hzuc_lt, hzuc_sec⟩ := hN_zuc m_r hmr_ge_Nzuc
  set m := (len_comb (2 ^ n)).size - 1
  have hm_eq : m = (zucLen (2 ^ m_r)).size - 1 := by
    dsimp only [m, len_comb]; rw [hmr_eq]
  have hcm_lb : n / c_m ≤ m := by
    rw [hm_eq]
    have h1 : n / (c_m1 * c_m2) = (n / c_m1) / c_m2 := (Nat.div_div_eq_div_mul n c_m1 c_m2).symm
    exact h1 ▸ (Nat.div_le_div_right hmr_lb).trans hm_lb
  have hcm_ub : m ≤ n := by rw [hm_eq]; exact hm_ub.trans hmr_ub
  refine ⟨⟨hcm_lb, hcm_ub⟩, ?_, ?_⟩
  · intro x hx α hα j hj
    dsimp only [cond_comb]
    rw [hmr_eq, hm_eq]
    have hj_div : j / D < 7 := (Nat.div_lt_iff_lt_mul hD).mpr (by dsimp only [D_tot] at hj; omega)
    have hj_mod : j % D < D := Nat.mod_lt j hD
    exact hzuc_lt _ (hadv_lt x hx α hα (j / D) hj_div) (j % D) hj_mod
  · intro α α' hα hα' hne f hf
    obtain ⟨Q, P, row, hP_sub, hP_disj, hBad_adv, hP_ent⟩ := hadv_sec α α' hα hα' hne f hf
    let T_of : ℕ → ℕ → Finset ℕ := fun q z' =>
      (P q).filter fun x => advCond (2 ^ n, f x, α', (row q).val) = z'
    have hT_ok : ∀ q ∈ Q, ∀ z' : ℕ,
        ∃ (G : Finset ℕ) (ρ : ℕ → Fin D),
          G ⊆ T_of q z' ∧
          2 ^ (m_r / c_e2) * (T_of q z' \ G).card ≤ (T_of q z').card ∧
          ∀ (j : Fin D) (z : ℕ),
            2 ^ (98 * m / 100) * (G.filter fun x => ρ x = j ∧ zuc (2 ^ m_r, advCond (2 ^ n, x, α, (row q).val), j.val) = z).card ≤
              (G.filter fun x => ρ x = j).card := by
      intro q hqQ z'
      rw [hm_eq]
      refine hzuc_sec (T_of q z') (fun x => advCond (2 ^ n, x, α, (row q).val))
        (fun x hx => hadv_lt x (Finset.mem_range.mp (hP_sub q hqQ (Finset.mem_filter.mp hx).1)) α hα (row q).val (row q).isLt)
        (fun z => ?_)
      have hfil : (T_of q z').filter (fun x => advCond (2 ^ n, x, α, (row q).val) = z) =
          (P q).filter (fun x => advCond (2 ^ n, x, α, (row q).val) = z ∧
            advCond (2 ^ n, f x, α', (row q).val) = z') := by
        ext x; simp only [T_of, Finset.mem_filter]; tauto
      rw [hfil]; exact hP_ent q hqQ z' z
    let G_of : ℕ → ℕ → Finset ℕ := fun q z' => if hqQ : q ∈ Q then (hT_ok q hqQ z').choose else ∅
    let ρ_of : ℕ → ℕ → ℕ → Fin D := fun q z' => if hqQ : q ∈ Q then (hT_ok q hqQ z').choose_spec.choose else fun _ => ⟨0, hD⟩
    have hG_spec : ∀ q ∈ Q, ∀ z' : ℕ,
        G_of q z' ⊆ T_of q z' ∧
        2 ^ (m_r / c_e2) * (T_of q z' \ G_of q z').card ≤ (T_of q z').card ∧
        ∀ (j : Fin D) (z : ℕ),
          2 ^ (98 * m / 100) * ((G_of q z').filter fun x => ρ_of q z' x = j ∧
            zuc (2 ^ m_r, advCond (2 ^ n, x, α, (row q).val), j.val) = z).card ≤
            ((G_of q z').filter fun x => ρ_of q z' x = j).card := by
      intro q hqQ z'; simp only [G_of, ρ_of, dif_pos hqQ]; exact (hT_ok q hqQ z').choose_spec.choose_spec
    let enc : ℕ × ℕ × Fin D → ℕ := fun t => Nat.pair t.1 (Nat.pair t.2.1 t.2.2.val)
    let qOf : ℕ → ℕ := fun k => (Nat.unpair k).1
    let z'Of : ℕ → ℕ := fun k => (Nat.unpair (Nat.unpair k).2).1
    let jOf : ℕ → ℕ := fun k => (Nat.unpair (Nat.unpair k).2).2
    let I_good : Finset (ℕ × ℕ × Fin D) := Q ×ˢ (range (2 ^ m_r) ×ˢ Finset.univ)
    let Q_new : Finset ℕ := I_good.image enc
    let S_new : ℕ → Finset ℕ := fun k =>
      if hj : jOf k < D then (G_of (qOf k) (z'Of k)).filter fun x => ρ_of (qOf k) (z'Of k) x = ⟨jOf k, hj⟩ else ∅
    let r_new : ℕ → Fin D_tot := fun k =>
      if hj : jOf k < D then
        ⟨(row (qOf k)).val * D + jOf k, by
          have hi : (row (qOf k)).val < 7 := (row (qOf k)).isLt
          have hmul : ((row (qOf k)).val + 1) * D ≤ 7 * D := Nat.mul_le_mul_right D hi
          rw [Nat.add_mul, one_mul] at hmul; dsimp only [D_tot]; omega⟩
      else ⟨0, by dsimp only [D_tot]; omega⟩
    let s'_new : ℕ → ℕ := fun k => zuc (2 ^ m_r, z'Of k, jOf k)
    have henc_dec : ∀ t : ℕ × ℕ × Fin D,
        qOf (enc t) = t.1 ∧ z'Of (enc t) = t.2.1 ∧ jOf (enc t) = t.2.2.val := fun ⟨q, z', j⟩ => by
      simp only [enc, qOf, z'Of, jOf, Nat.unpair_pair, and_self]
    refine ⟨Q_new, S_new, r_new, s'_new, ?_, ?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨⟨q, z', j⟩, hmem, rfl⟩ := Finset.mem_image.mp hk
      have hqQ : q ∈ Q := (Finset.mem_product.mp hmem).1
      obtain ⟨hq_eq, hz_eq, hj_eq⟩ := henc_dec (q, z', j)
      intro x hx
      simp only [S_new, hq_eq, hz_eq, hj_eq, dif_pos j.isLt, Finset.mem_filter] at hx
      exact hP_sub q hqQ (Finset.mem_filter.mp ((hG_spec q hqQ z').1 hx.1)).1
    · intro k₁ hk₁ k₂ hk₂ hne_k
      obtain ⟨⟨q₁, z₁, j₁⟩, h1, rfl⟩ := Finset.mem_image.mp hk₁
      obtain ⟨⟨q₂, z₂, j₂⟩, h2, rfl⟩ := Finset.mem_image.mp hk₂
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hq1 : q₁ ∈ Q := (Finset.mem_product.mp h1).1
      have hq2 : q₂ ∈ Q := (Finset.mem_product.mp h2).1
      obtain ⟨hq1e, hz1e, hj1e⟩ := henc_dec (q₁, z₁, j₁)
      obtain ⟨hq2e, hz2e, hj2e⟩ := henc_dec (q₂, z₂, j₂)
      simp only [S_new, hq1e, hz1e, hj1e, dif_pos j₁.isLt, Finset.mem_filter] at hx1
      simp only [S_new, hq2e, hz2e, hj2e, dif_pos j₂.isLt, Finset.mem_filter] at hx2
      have hT1 := (hG_spec q₁ hq1 z₁).1 hx1.1
      have hT2 := (hG_spec q₂ hq2 z₂).1 hx2.1
      have hqeq : q₁ = q₂ := by
        by_contra hqne
        exact Finset.disjoint_left.mp (hP_disj q₁ hq1 q₂ hq2 hqne)
          (Finset.mem_filter.mp hT1).1 (Finset.mem_filter.mp hT2).1
      subst hqeq
      have hzeq : z₁ = z₂ := (Finset.mem_filter.mp hT1).2.symm.trans (Finset.mem_filter.mp hT2).2
      subst hzeq
      have hjeq : j₁ = j₂ := by
        have h := hx1.2.symm.trans hx2.2
        exact Fin.ext (congrArg Fin.val h)
      subst hjeq; exact hne_k rfl
    · -- Bad set cardinality bound in pure `ℕ`!
      have hsub_bad : range (2 ^ n) \ Q_new.biUnion S_new ⊆
          (range (2 ^ n) \ Q.biUnion P) ∪
          (Q ×ˢ range (2 ^ m_r)).biUnion (fun qz => T_of qz.1 qz.2 \ G_of qz.1 qz.2) := by
        intro x hx
        obtain ⟨hxR, hxNot⟩ := Finset.mem_sdiff.mp hx
        by_cases hQP : x ∈ Q.biUnion P
        · refine Finset.mem_union_right _ ?_
          obtain ⟨q, hqQ, hxP⟩ := Finset.mem_biUnion.mp hQP
          set z' := advCond (2 ^ n, f x, α', (row q).val)
          have hz'_lt : z' < 2 ^ m_r :=
            hadv_lt (f x) (hf x (Finset.mem_range.mp hxR)) α' hα' (row q).val (row q).isLt
          have hxT : x ∈ T_of q z' := Finset.mem_filter.mpr ⟨hxP, rfl⟩
          have hxNotG : x ∉ G_of q z' := by
            intro hxG; apply hxNot
            let j := ρ_of q z' x
            refine Finset.mem_biUnion.mpr ⟨enc (q, z', j), Finset.mem_image.mpr
              ⟨(q, z', j), Finset.mem_product.mpr ⟨hqQ, Finset.mem_product.mpr ⟨Finset.mem_range.mpr hz'_lt, Finset.mem_univ _⟩⟩, rfl⟩, ?_⟩
            obtain ⟨hqe, hze, hje⟩ := henc_dec (q, z', j)
            simp only [S_new, hqe, hze, hje, dif_pos j.isLt, Finset.mem_filter]
            exact ⟨hxG, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨(q, z'), Finset.mem_product.mpr ⟨hqQ, Finset.mem_range.mpr hz'_lt⟩,
            Finset.mem_sdiff.mpr ⟨hxT, hxNotG⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxR, hQP⟩)
      have hcard_bad : (range (2 ^ n) \ Q_new.biUnion S_new).card ≤
          (range (2 ^ n) \ Q.biUnion P).card +
          ∑ qz ∈ Q ×ˢ range (2 ^ m_r), (T_of qz.1 qz.2 \ G_of qz.1 qz.2).card :=
        (Finset.card_le_card hsub_bad).trans ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left Finset.card_biUnion_le _))
      have hsum_T : ∑ qz ∈ Q ×ˢ range (2 ^ m_r), (T_of qz.1 qz.2).card ≤ 2 ^ n := by
        have hdisjT : Set.PairwiseDisjoint ((Q ×ˢ range (2 ^ m_r) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ))
            (fun qz => T_of qz.1 qz.2) := by
          rintro ⟨q₁, z₁⟩ h1 ⟨q₂, z₂⟩ h2 hne_t
          rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
          have hq1 : q₁ ∈ Q := (Finset.mem_product.mp h1).1
          have hq2 : q₂ ∈ Q := (Finset.mem_product.mp h2).1
          have hqeq : q₁ = q₂ := by
            by_contra hqne
            exact Finset.disjoint_left.mp (hP_disj q₁ hq1 q₂ hq2 hqne)
              (Finset.mem_filter.mp hx1).1 (Finset.mem_filter.mp hx2).1
          subst hqeq
          exact hne_t (Prod.ext rfl ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2))
        rw [← Finset.card_biUnion hdisjT]
        exact (Finset.card_le_card (fun x hx => by
          obtain ⟨⟨q, z'⟩, hqz, hxT⟩ := Finset.mem_biUnion.mp hx
          exact hP_sub q (Finset.mem_product.mp hqz).1 (Finset.mem_filter.mp hxT).1)).trans (by simp)
      have hzuc_bad : 2 ^ (m_r / c_e2) * ∑ qz ∈ Q ×ˢ range (2 ^ m_r), (T_of qz.1 qz.2 \ G_of qz.1 qz.2).card ≤ 2 ^ n := by
        calc 2 ^ (m_r / c_e2) * _
            = ∑ qz ∈ Q ×ˢ range (2 ^ m_r), 2 ^ (m_r / c_e2) * (T_of qz.1 qz.2 \ G_of qz.1 qz.2).card :=
              Finset.mul_sum _ _ _
          _ ≤ ∑ qz ∈ Q ×ˢ range (2 ^ m_r), (T_of qz.1 qz.2).card :=
              Finset.sum_le_sum (fun qz hqz => (hG_spec qz.1 (Finset.mem_product.mp hqz).1 qz.2).2.1)
          _ ≤ 2 ^ n := hsum_T
      have hce_le1 : n / c_e + 1 ≤ n / c_e1 := by
        have h1 : 2 * (n / c_e) * c_e1 ≤ n := by
          have hle : 2 * c_e1 ≤ c_e := by dsimp only [c_e]; omega
          calc 2 * (n / c_e) * c_e1 = (n / c_e) * (2 * c_e1) := by ring
            _ ≤ (n / c_e) * c_e := Nat.mul_le_mul_left _ hle
            _ ≤ n := Nat.div_mul_le_self n c_e
        have h2 : (n / c_e + 1) * c_e1 ≤ n := by
          have h3 : n / c_e * c_e1 + c_e1 ≤ n := by
            have h4 : 2 * (n / c_e) * c_e1 ≤ n := h1
            have h5 : 4 * c_e1 ≤ n := by omega
            have h6 : n / c_e ≤ n / (2 * c_e1) := Nat.div_le_div_left (by dsimp only [c_e]; omega) (by omega)
            have h7 : (n / c_e) * c_e1 ≤ n / 2 := by
              have h7a := Nat.mul_le_mul_right c_e1 h6
              have h8 : (n / (2 * c_e1)) * (2 * c_e1) ≤ n := Nat.div_mul_le_self n _
              have h8b : 2 * ((n / (2 * c_e1)) * c_e1) = (n / (2 * c_e1)) * (2 * c_e1) := by ring
              omega
            omega
          linarith
        exact (Nat.le_div_iff_mul_le hce1).mpr h2
      have hce_le2 : n / c_e + 1 ≤ m_r / c_e2 := by
        have hmul1 : (n / c_e + 1) * (c_m1 * c_e2) ≤ n := by
          have h6 : n / c_e ≤ n / (2 * (c_m1 * c_e2)) :=
            Nat.div_le_div_left (by dsimp only [c_e]; omega) (Nat.mul_pos (by omega) (Nat.mul_pos hcm1 hce2))
          have h7 : (n / (2 * (c_m1 * c_e2))) * (2 * (c_m1 * c_e2)) ≤ n := Nat.div_mul_le_self n _
          have h8 : (n / c_e) * (c_m1 * c_e2) ≤ n / 2 := by
            have h9 := Nat.mul_le_mul_right (c_m1 * c_e2) h6
            have h9b : 2 * ((n / (2 * (c_m1 * c_e2))) * (c_m1 * c_e2)) =
                (n / (2 * (c_m1 * c_e2))) * (2 * (c_m1 * c_e2)) := by ring
            omega
          have h10 : 4 * (c_m1 * c_e2) ≤ n := by
            have : 4 * (c_m1 * c_e2) = 4 * c_m1 * c_e2 := by ring
            omega
          rw [Nat.add_mul, one_mul]; omega
        have hdiv1 : n / c_e + 1 ≤ (n / c_m1) / c_e2 := by
          rw [Nat.div_div_eq_div_mul]
          exact (Nat.le_div_iff_mul_le (Nat.mul_pos hcm1 hce2)).mpr hmul1
        exact hdiv1.trans (Nat.div_le_div_right hmr_lb)
      have hb1 : 2 ^ (n / c_e + 1) * (range (2 ^ n) \ Q.biUnion P).card ≤ 2 ^ n :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hce_le1)).trans hBad_adv
      have hb2 : 2 ^ (n / c_e + 1) * ∑ qz ∈ Q ×ˢ range (2 ^ m_r), (T_of qz.1 qz.2 \ G_of qz.1 qz.2).card ≤ 2 ^ n :=
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hce_le2)).trans hzuc_bad
      have htot : 2 * (2 ^ (n / c_e) * (range (2 ^ n) \ Q_new.biUnion S_new).card) ≤ 2 * 2 ^ n := by
        calc 2 * (2 ^ (n / c_e) * (range (2 ^ n) \ Q_new.biUnion S_new).card)
            = 2 ^ (n / c_e + 1) * (range (2 ^ n) \ Q_new.biUnion S_new).card := by rw [pow_succ']; ring
          _ ≤ 2 ^ (n / c_e + 1) * ((range (2 ^ n) \ Q.biUnion P).card +
                ∑ qz ∈ Q ×ˢ range (2 ^ m_r), (T_of qz.1 qz.2 \ G_of qz.1 qz.2).card) :=
              Nat.mul_le_mul_left _ hcard_bad
          _ = 2 ^ (n / c_e + 1) * (range (2 ^ n) \ Q.biUnion P).card +
                2 ^ (n / c_e + 1) * ∑ qz ∈ Q ×ˢ range (2 ^ m_r), (T_of qz.1 qz.2 \ G_of qz.1 qz.2).card :=
              Nat.mul_add _ _ _
          _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add hb1 hb2
          _ = 2 * 2 ^ n := by ring
      omega
    · -- Constant tampered output + 98% min-entropy on each `S_new k`!
      intro k hk
      obtain ⟨⟨q, z', j⟩, hmem, rfl⟩ := Finset.mem_image.mp hk
      have hqQ : q ∈ Q := (Finset.mem_product.mp hmem).1
      obtain ⟨hqe, hze, hje⟩ := henc_dec (q, z', j)
      have hr_val : (r_new (enc (q, z', j))).val = (row q).val * D + j.val := by
        simp only [r_new, hqe, hje, dif_pos j.isLt]
      have hr_div : (r_new (enc (q, z', j))).val / D = (row q).val := by
        rw [hr_val, mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt j.isLt, add_zero]
      have hr_mod : (r_new (enc (q, z', j))).val % D = j.val := by
        rw [hr_val, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
      have hS_eq : S_new (enc (q, z', j)) = (G_of q z').filter fun x => ρ_of q z' x = j := by
        simp only [S_new, hqe, hze, hje, dif_pos j.isLt]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [hS_eq] at hx
        have hxT := (hG_spec q hqQ z').1 (Finset.mem_filter.mp hx).1
        have hfx := (Finset.mem_filter.mp hxT).2
        dsimp only [cond_comb, s'_new]
        rw [hmr_eq, hr_div, hr_mod, hze, hje, hfx]
      · intro s
        rw [hS_eq]
        have hfil : ((G_of q z').filter fun x => ρ_of q z' x = j).filter
            (fun x => cond_comb (2 ^ n, x, α, (r_new (enc (q, z', j))).val) = s) =
            (G_of q z').filter fun x => ρ_of q z' x = j ∧
              zuc (2 ^ m_r, advCond (2 ^ n, x, α, (row q).val), j.val) = s := by
          ext x; simp only [Finset.mem_filter, cond_comb, hmr_eq, hr_div, hr_mod]; tauto
        rw [hfil]
        exact (hG_spec q hqQ z').2.2 j s

end OMA.R_Erdos78_erdos_78_variants_li_strongly_explicit_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
