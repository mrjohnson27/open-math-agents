import OMAReductions.R_oeis_a290815_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace HarmonicWindow1200

open OMA.S_oeis_a290815

private def gcdAux : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | f + 1, a, b => match b with | 0 => a | _ => gcdAux f b (Nat.mod a b)

private theorem gcdAux_eq_gcd :
    ∀ (k a b : ℕ), b < 2 ^ k → gcdAux (2 * k + 1) a b = Nat.gcd a b := by
  intro k
  induction k with
  | zero =>
    intro a b hb
    have hb0 : b = 0 := by omega
    subst hb0; simp [gcdAux]
  | succ k ih =>
    intro a b hb
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
    rw [heq]
    cases b with
    | zero => simp [gcdAux]
    | succ b' =>
      set b := b' + 1
      change gcdAux ((2 * k + 1) + 1) b (a % b) = Nat.gcd a b
      cases hr : a % b with
      | zero =>
        simp only [gcdAux]
        rw [Nat.gcd_comm, Nat.gcd_rec, hr, Nat.gcd_zero_left]
      | succ r' =>
        set r := r' + 1
        change gcdAux (2 * k + 1) r (b % r) = Nat.gcd a b
        have hlt : b % r < 2 ^ k := by
          have hrpos : 0 < r := Nat.succ_pos r'
          have hrb : r < b := by rw [← hr]; exact Nat.mod_lt a (Nat.succ_pos b')
          have h2k : b < 2 * 2 ^ k := by rw [pow_succ'] at hb; exact hb
          by_cases h2 : 2 * r ≤ b
          · have h1 : b % r < r := Nat.mod_lt b hrpos
            omega
          · have hdiv : b / r = 1 := by apply Nat.div_eq_of_lt_le <;> omega
            have hrem : b % r = b - r := by
              have h := Nat.div_add_mod b r; rw [hdiv, mul_one] at h; omega
            omega
        rw [ih r (b % r) hlt]
        have h1 : Nat.gcd r (b % r) = Nat.gcd b r := by
          rw [Nat.gcd_comm r, ← Nat.gcd_rec, Nat.gcd_comm]
        have h2 : Nat.gcd b r = Nat.gcd a b := by
          rw [← hr, Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]
        rw [h1, h2]

private def pairLoopMod (M m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, num, _ => num
  | k + 1, num, den =>
    match gcdAux 21 m (Nat.add k 1) with
    | 1 =>
      let d := Nat.mul (Nat.add k 1) (Nat.sub m (Nat.add k 1))
      pairLoopMod M m k (Nat.mod (Nat.add (Nat.mul num d) den) M) (Nat.mod (Nat.mul den d) M)
    | _ => pairLoopMod M m k num den

private def pairLoopExact (m : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, num, den => (num, den)
  | k + 1, num, den =>
    match gcdAux 21 m (Nat.add k 1) with
    | 1 =>
      let d := Nat.mul (Nat.add k 1) (Nat.sub m (Nat.add k 1))
      pairLoopExact m k (num * d + den) (den * d)
    | _ => pairLoopExact m k num den

private theorem pairLoopMod_eq (M m : ℕ) :
    ∀ (n num den : ℕ),
      pairLoopMod M m n (num % M) (den % M) = (pairLoopExact m n num den).1 % M := by
  intro n
  induction n with
  | zero => intro num den; rfl
  | succ k ih =>
    intro num den
    unfold pairLoopMod pairLoopExact
    cases gcdAux 21 m (Nat.add k 1) with
    | zero => exact ih num den
    | succ g =>
      cases g with
      | zero =>
        dsimp only
        set d := Nat.mul (Nat.add k 1) (Nat.sub m (Nat.add k 1))
        have h1 : Nat.mod (Nat.add (Nat.mul (num % M) d) (den % M)) M = (num * d + den) % M := by
          change (num % M * d + den % M) % M = (num * d + den) % M
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mod_mod, ← Nat.add_mod]
        have h2 : Nat.mod (Nat.mul (den % M) d) M = (den * d) % M := by
          change (den % M * d) % M = (den * d) % M
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        rw [h1, h2]
        exact ih (num * d + den) (den * d)
      | succ g' => exact ih num den

private theorem coprime_sub_of_coprime {m k : ℕ} (hk : k ≤ m) (hcop : Nat.Coprime k m) :
    Nat.Coprime (m - k) m := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.dvd_one.mp
  have h1 : Nat.gcd (m - k) m ∣ m - k := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (m - k) m ∣ m := Nat.gcd_dvd_right _ _
  have h3 : Nat.gcd (m - k) m ∣ k := by
    simpa [show m - (m - k) = k by omega] using Nat.dvd_sub h2 h1
  rw [← hcop.gcd_eq_one]
  exact Nat.dvd_gcd h3 h2

private theorem pairLoopExact_spec (m : ℕ) (hm : m ≤ 1200) :
    ∀ (n : ℕ), 2 * n < m → ∀ (num den : ℕ), 0 < den →
      0 < (pairLoopExact m n num den).2 ∧
      ((pairLoopExact m n num den).1 : ℚ) / ((pairLoopExact m n num den).2 : ℚ) =
        (num : ℚ) / (den : ℚ) +
          ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k m),
            (1 : ℚ) / ((k * (m - k) : ℕ) : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro _ num den hden
    simp [pairLoopExact, hden]
  | succ k ih =>
    intro hn num den hden
    have hgcd : gcdAux 21 m (Nat.add k 1) = Nat.gcd (k + 1) m := by
      change gcdAux 21 m (k + 1) = Nat.gcd (k + 1) m
      rw [gcdAux_eq_gcd 10 m (k + 1) (by omega), Nat.gcd_comm]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ (Finset.Icc 1 k).filter (fun x => Nat.Coprime x m) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    unfold pairLoopExact
    rw [hgcd]
    by_cases hcop : Nat.Coprime (k + 1) m
    · have hg1 : Nat.gcd (k + 1) m = 1 := hcop
      rw [hg1]
      set d := (k + 1) * (m - (k + 1))
      change 0 < (pairLoopExact m k (num * d + den) (den * d)).2 ∧
        ((pairLoopExact m k (num * d + den) (den * d)).1 : ℚ) /
          ((pairLoopExact m k (num * d + den) (den * d)).2 : ℚ) = _
      have hd0 : 0 < d := Nat.mul_pos (by omega) (by omega)
      have hrec := ih (by omega) (num * d + den) (den * d) (Nat.mul_pos hden hd0)
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2, hIcc, Finset.filter_insert, if_pos hcop, Finset.sum_insert hnotmem]
      have hq_den : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq_d : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hstep : ((num * d + den : ℕ) : ℚ) / ((den * d : ℕ) : ℚ) =
          (num : ℚ) / (den : ℚ) + (1 : ℚ) / (d : ℚ) := by
        simp only [Nat.cast_add, Nat.cast_mul]
        field_simp
      rw [hstep]
      ring
    · have hgne1 : Nat.gcd (k + 1) m ≠ 1 := hcop
      have hmatch : (match Nat.gcd (k + 1) m with
          | 1 =>
            let d := Nat.mul (Nat.add k 1) (Nat.sub m (Nat.add k 1))
            pairLoopExact m k (num * d + den) (den * d)
          | _ => pairLoopExact m k num den) = pairLoopExact m k num den := by
        cases hgv : Nat.gcd (k + 1) m with
        | zero => rfl
        | succ g =>
          cases g with
          | zero => exact (hgne1 hgv).elim
          | succ g' => rfl
      rw [hmatch]
      have hrec := ih (by omega) num den hden
      refine ⟨hrec.1, ?_⟩
      rw [hrec.2, hIcc, Finset.filter_insert, if_neg hcop]

private theorem pairLoopExact_den_coprime (m : ℕ) (hm : m ≤ 1200) :
    ∀ (n : ℕ), 2 * n < m → ∀ (num den : ℕ), Nat.Coprime den m →
      Nat.Coprime (pairLoopExact m n num den).2 m := by
  intro n
  induction n with
  | zero => intro _ num den hden; exact hden
  | succ k ih =>
    intro hn num den hden
    have hgcd : gcdAux 21 m (Nat.add k 1) = Nat.gcd (k + 1) m := by
      change gcdAux 21 m (k + 1) = Nat.gcd (k + 1) m
      rw [gcdAux_eq_gcd 10 m (k + 1) (by omega), Nat.gcd_comm]
    unfold pairLoopExact
    rw [hgcd]
    cases hgv : Nat.gcd (k + 1) m with
    | zero => exact ih (by omega) num den hden
    | succ g =>
      cases g with
      | zero =>
        dsimp only
        have hcop : Nat.Coprime (k + 1) m := hgv
        have hd_cop : Nat.Coprime ((k + 1) * (m - (k + 1))) m :=
          hcop.mul_left (coprime_sub_of_coprime (by omega) hcop)
        exact ih (by omega) _ _ (hden.mul_left hd_cop)
      | succ g' => exact ih (by omega) num den hden

private theorem H_one_eq_pair_sum {m : ℕ} (hm3 : 3 ≤ m) :
    H 1 m = (m : ℚ) *
      ∑ k ∈ (Finset.Icc 1 ((m - 1) / 2)).filter (fun k => Nat.Coprime k m),
        (1 : ℚ) / ((k * (m - k) : ℕ) : ℚ) := by
  unfold H
  simp only [pow_one]
  set S := (Finset.Icc 1 m).filter (fun k => Nat.Coprime k m)
  set A := (Finset.Icc 1 ((m - 1) / 2)).filter (fun k => Nat.Coprime k m)
  have hdisj : Disjoint A (A.image fun k => m - k) := by
    rw [Finset.disjoint_left]
    intro x hxA hxImg
    obtain ⟨k, hkA, rfl⟩ := Finset.mem_image.mp hxImg
    rw [Finset.mem_filter, Finset.mem_Icc] at hxA hkA
    omega
  have hS_eq : S = A ∪ A.image (fun k => m - k) := by
    ext k
    simp only [S, A, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hk1, hkm⟩, hcop⟩
      have hne_m : k ≠ m := by
        intro h
        rw [h] at hcop
        have : m = 1 := by simpa [Nat.coprime_self] using hcop
        omega
      have hne_half : 2 * k ≠ m := by
        intro h
        have hdvd : k ∣ m := ⟨2, by omega⟩
        have hk_eq : k = 1 := by
          have := Nat.gcd_eq_left hdvd
          rw [hcop.gcd_eq_one] at this
          exact this.symm
        omega
      by_cases hlt : 2 * k < m
      · exact Or.inl ⟨⟨hk1, by omega⟩, hcop⟩
      · refine Or.inr ⟨m - k, ⟨⟨by omega, by omega⟩, coprime_sub_of_coprime hkm hcop⟩, by omega⟩
    · rintro (⟨⟨hk1, hkh⟩, hcop⟩ | ⟨j, ⟨⟨hj1, hjh⟩, hcop⟩, rfl⟩)
      · exact ⟨⟨hk1, by omega⟩, hcop⟩
      · exact ⟨⟨by omega, by omega⟩, coprime_sub_of_coprime (by omega) hcop⟩
  have hinj : Set.InjOn (fun k => m - k) (A : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
    omega
  rw [hS_eq, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmk_ne : (m : ℚ) - (k : ℚ) ≠ 0 := by
    have : ((m - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [Nat.cast_sub (by omega)] at this
  rw [Nat.cast_mul, Nat.cast_sub (by omega)]
  field_simp
  ring

private def valid (m : ℕ) : Bool :=
  match Nat.mod m 3 with
  | 0 => true
  | _ =>
    let M := if Nat.beq m 793 then Nat.mul (Nat.mul m m) m else Nat.mul m m
    not (Nat.beq (pairLoopMod M m (Nat.div (Nat.sub m 1) 2) 0 1) 0)

private def checkRange : ℕ → ℕ → Bool
  | 0, _ => true
  | n + 1, m => and (valid m) (checkRange n (Nat.add m 1))

private theorem checkRange_spec (n a : ℕ) (h : checkRange n a = true) :
    ∀ m, a ≤ m → m < a + n → valid m = true := by
  induction n generalizing a with
  | zero => intro m hm1 hm2; omega
  | succ n ih =>
    unfold checkRange at h
    rw [Bool.and_eq_true] at h
    intro m hm1 hm2
    rcases hm1.eq_or_lt with rfl | hgt
    · exact h.1
    · exact ih (a + 1) h.2 m hgt (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b00 : checkRange 30 601 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b01 : checkRange 30 631 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b02 : checkRange 30 661 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b03 : checkRange 30 691 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b04 : checkRange 30 721 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b05 : checkRange 30 751 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b06 : checkRange 30 781 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b07 : checkRange 30 811 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b08 : checkRange 30 841 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b09 : checkRange 30 871 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b10 : checkRange 30 901 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b11 : checkRange 30 931 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b12 : checkRange 30 961 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b13 : checkRange 30 991 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b14 : checkRange 30 1021 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b15 : checkRange 30 1051 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b16 : checkRange 30 1081 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b17 : checkRange 30 1111 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b18 : checkRange 30 1141 = true := by decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem b19 : checkRange 30 1171 = true := by decide +kernel

private theorem window (m : ℕ) (lo : 600 < m) (hi : m ≤ 1200) : valid m = true := by
  by_cases h0 : m < 631
  · exact checkRange_spec 30 601 b00 m (by omega) h0
  by_cases h1 : m < 661
  · exact checkRange_spec 30 631 b01 m (by omega) h1
  by_cases h2 : m < 691
  · exact checkRange_spec 30 661 b02 m (by omega) h2
  by_cases h3 : m < 721
  · exact checkRange_spec 30 691 b03 m (by omega) h3
  by_cases h4 : m < 751
  · exact checkRange_spec 30 721 b04 m (by omega) h4
  by_cases h5 : m < 781
  · exact checkRange_spec 30 751 b05 m (by omega) h5
  by_cases h6 : m < 811
  · exact checkRange_spec 30 781 b06 m (by omega) h6
  by_cases h7 : m < 841
  · exact checkRange_spec 30 811 b07 m (by omega) h7
  by_cases h8 : m < 871
  · exact checkRange_spec 30 841 b08 m (by omega) h8
  by_cases h9 : m < 901
  · exact checkRange_spec 30 871 b09 m (by omega) h9
  by_cases h10 : m < 931
  · exact checkRange_spec 30 901 b10 m (by omega) h10
  by_cases h11 : m < 961
  · exact checkRange_spec 30 931 b11 m (by omega) h11
  by_cases h12 : m < 991
  · exact checkRange_spec 30 961 b12 m (by omega) h12
  by_cases h13 : m < 1021
  · exact checkRange_spec 30 991 b13 m (by omega) h13
  by_cases h14 : m < 1051
  · exact checkRange_spec 30 1021 b14 m (by omega) h14
  by_cases h15 : m < 1081
  · exact checkRange_spec 30 1051 b15 m (by omega) h15
  by_cases h16 : m < 1111
  · exact checkRange_spec 30 1081 b16 m (by omega) h16
  by_cases h17 : m < 1141
  · exact checkRange_spec 30 1111 b17 m (by omega) h17
  by_cases h18 : m < 1171
  · exact checkRange_spec 30 1141 b18 m (by omega) h18
  exact checkRange_spec 30 1171 b19 m (by omega) (by omega)

end HarmonicWindow1200

theorem OMA.solution : OMA.R_oeis_a290815_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m e lo hm1200 hm3 h3 he5 hdvd
  exfalso
  have hchk := HarmonicWindow1200.window m lo hm1200
  unfold HarmonicWindow1200.valid at hchk
  have hmod3 : Nat.mod m 3 ≠ 0 := by
    change m % 3 ≠ 0
    exact mt Nat.dvd_of_mod_eq_zero h3
  cases hm3v : Nat.mod m 3 with
  | zero => exact hmod3 hm3v
  | succ r =>
    rw [hm3v] at hchk
    dsimp only at hchk
    have hdvd4 : ((m ^ 4 : ℕ) : ℤ) ∣ (OMA.S_oeis_a290815.H 1 m).num := by
      rw [Nat.cast_pow]
      exact (pow_dvd_pow (m : ℤ) (by omega : 4 ≤ e)).trans hdvd
    set num := (HarmonicWindow1200.pairLoopExact m ((m - 1) / 2) 0 1).1
    set den := (HarmonicWindow1200.pairLoopExact m ((m - 1) / 2) 0 1).2
    obtain ⟨hden_pos, hfrac_eq⟩ :=
      HarmonicWindow1200.pairLoopExact_spec m hm1200 ((m - 1) / 2) (by omega) 0 1 (by omega)
    simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add] at hfrac_eq
    have hH_eq : OMA.S_oeis_a290815.H 1 m = ((m * num : ℕ) : ℚ) / (den : ℚ) := by
      rw [HarmonicWindow1200.H_one_eq_pair_sum hm3, ← hfrac_eq, Nat.cast_mul, mul_div_assoc]
    have hnum_den : ((m * num : ℕ) : ℤ) * ((OMA.S_oeis_a290815.H 1 m).den : ℤ) =
        (OMA.S_oeis_a290815.H 1 m).num * (den : ℤ) := by
      have hq1 : ((OMA.S_oeis_a290815.H 1 m).num : ℚ) / ((OMA.S_oeis_a290815.H 1 m).den : ℚ) =
          ((m * num : ℕ) : ℚ) / (den : ℚ) := by
        rw [Rat.num_div_den, hH_eq]
      have hd1 : ((OMA.S_oeis_a290815.H 1 m).den : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (OMA.S_oeis_a290815.H 1 m).den_nz
      have hd2 : (den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq2 : ((m * num : ℕ) : ℚ) * ((OMA.S_oeis_a290815.H 1 m).den : ℚ) =
          ((OMA.S_oeis_a290815.H 1 m).num : ℚ) * (den : ℚ) := by
        field_simp at hq1
        linarith
      exact_mod_cast hq2
    have hden_dvd : (OMA.S_oeis_a290815.H 1 m).den ∣ den := by
      have hcop_q : Nat.Coprime (OMA.S_oeis_a290815.H 1 m).num.natAbs (OMA.S_oeis_a290815.H 1 m).den :=
        (OMA.S_oeis_a290815.H 1 m).reduced
      have hdiv_z : ((OMA.S_oeis_a290815.H 1 m).den : ℤ) ∣
          (OMA.S_oeis_a290815.H 1 m).num * (den : ℤ) :=
        ⟨(m * num : ℕ), by linarith⟩
      have hdiv_n : (OMA.S_oeis_a290815.H 1 m).den ∣
          (OMA.S_oeis_a290815.H 1 m).num.natAbs * den := by
        have := Int.natAbs_dvd_natAbs.mpr hdiv_z
        simpa [Int.natAbs_mul] using this
      exact hcop_q.symm.dvd_of_dvd_mul_left hdiv_n
    have hden_cop_m : Nat.Coprime den m :=
      HarmonicWindow1200.pairLoopExact_den_coprime m hm1200 ((m - 1) / 2) (by omega) 0 1
        (Nat.coprime_one_left m)
    have hqden_cop_m : Nat.Coprime (OMA.S_oeis_a290815.H 1 m).den m :=
      hden_cop_m.coprime_dvd_left hden_dvd
    have hM_dvd_prod : ((m ^ 4 : ℕ) : ℤ) ∣ ((m * num : ℕ) : ℤ) * ((OMA.S_oeis_a290815.H 1 m).den : ℤ) := by
      rw [hnum_den]
      exact dvd_mul_of_dvd_left hdvd4 _
    have hM_dvd_prod_n : m ^ 4 ∣ m * num * (OMA.S_oeis_a290815.H 1 m).den := by
      exact_mod_cast hM_dvd_prod
    have hm3_dvd_prod : m ^ 3 ∣ num * (OMA.S_oeis_a290815.H 1 m).den := by
      have h1 : m * m ^ 3 ∣ m * (num * (OMA.S_oeis_a290815.H 1 m).den) := by
        simpa [pow_succ', mul_assoc] using hM_dvd_prod_n
      exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < m)).mp h1
    have hqden_cop_m3 : Nat.Coprime (OMA.S_oeis_a290815.H 1 m).den (m ^ 3) :=
      hqden_cop_m.pow_right 3
    have hm3_dvd_num : m ^ 3 ∣ num := hqden_cop_m3.symm.dvd_of_dvd_mul_right hm3_dvd_prod
    set M := if Nat.beq m 793 then Nat.mul (Nat.mul m m) m else Nat.mul m m
    have hM_gt1 : 1 < M := by
      dsimp [M]; split_ifs <;> nlinarith
    have hmod_eq : HarmonicWindow1200.pairLoopMod M m (Nat.div (Nat.sub m 1) 2) 0 1 = num % M := by
      have h0 : 0 % M = 0 := Nat.zero_mod M
      have h1 : 1 % M = 1 := Nat.mod_eq_of_lt hM_gt1
      have h := HarmonicWindow1200.pairLoopMod_eq M m ((m - 1) / 2) 0 1
      rw [h0, h1] at h
      exact h
    rw [hmod_eq] at hchk
    change (!(num % M).beq 0) = true at hchk
    have hM_dvd : M ∣ num := by
      dsimp [M]
      split_ifs
      · simpa [pow_succ, mul_assoc] using hm3_dvd_num
      · exact dvd_trans ⟨m, by ring⟩ hm3_dvd_num
    have hzero : num % M = 0 := Nat.mod_eq_zero_of_dvd hM_dvd
    rw [hzero] at hchk
    exact Bool.noConfusion hchk
