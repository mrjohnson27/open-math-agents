import OMAStatements.S_mo_284804_c2
import Mathlib

namespace MK284
open OMA.S_mo_284804_c2

def Best (n a b d v : ℤ) : Prop :=
  (∃ i : ℤ, 0 ≤ i ∧ i ≤ d ∧ v = (b + a * i) % n) ∧
    ∀ i : ℤ, 0 ≤ i → i ≤ d → v ≤ (b + a * i) % n

theorem reduce {n a b a' b' d v : ℤ} (ha : a ≡ a' [ZMOD n]) (hb : b ≡ b' [ZMOD n])
    (hv : Best n a' b' d v) : Best n a b d v := by
  have key : ∀ i : ℤ, (b + a * i) % n = (b' + a' * i) % n := fun i =>
    hb.add (ha.mul_right i)
  obtain ⟨⟨i, hi0, hid, hvi⟩, hlow⟩ := hv
  exact ⟨⟨i, hi0, hid, by rw [key]; exact hvi⟩, fun j hj0 hjd => by rw [key]; exact hlow j hj0 hjd⟩

theorem reverse {n a b d v : ℤ} (hv : Best n (-a) (b + a * d) d v) : Best n a b d v := by
  have key : ∀ i : ℤ, b + a * i = b + a * d + -a * (d - i) := fun i => by ring
  obtain ⟨⟨i, hi0, hid, hvi⟩, hlow⟩ := hv
  refine ⟨⟨d - i, by omega, by omega, ?_⟩, fun j hj0 hjd => ?_⟩
  · rw [key (d - i), show d - (d - i) = i by ring]; exact hvi
  · rw [key j]; exact hlow (d - j) (by omega) (by omega)

theorem emod_le_self' {j n : ℤ} (hj : 0 ≤ j) (hn : 0 < n) : j % n ≤ j := by
  have h1 := Int.mul_ediv_add_emod j n
  have h2 : 0 ≤ j / n := Int.ediv_nonneg hj hn.le
  nlinarith

theorem trivial_case {n s t d : ℤ} (hn : 0 < n) (hs : 0 ≤ s) (ht : 0 ≤ t) (ht' : t < n)
    (hd : 0 ≤ d) (h : s = 0 ∨ (t + s * d) / n = 0) : Best n s t d t := by
  refine ⟨⟨0, le_refl _, hd, by simp [Int.emod_eq_of_lt ht ht']⟩, fun i hi0 hid => ?_⟩
  rcases h with h | h
  · subst h; simp [Int.emod_eq_of_lt ht ht']
  · have hlt : t + s * d < n := by
      by_contra hc
      push Not at hc
      have : 1 ≤ (t + s * d) / n := by
        rw [Int.le_ediv_iff_mul_le hn]; linarith
      omega
    have h1 : 0 ≤ t + s * i := by nlinarith
    have h2 : t + s * i < n := by nlinarith
    rw [Int.emod_eq_of_lt h1 h2]
    nlinarith

theorem cross {n s t d v : ℤ} (hn : 0 < n) (hs : 0 < s) (hsn : s ≤ n) (ht : 0 ≤ t)
    (ht' : t < n) (hd : 0 ≤ d) (hq : 0 < (t + s * d) / n)
    (hv : Best s (-n) (t - n) ((t + s * d) / n - 1) v) : Best n s t d (min t v) := by
  set q := (t + s * d) / n with hq_def
  have hqn : q * n ≤ t + s * d := by
    have := Int.mul_ediv_add_emod (t + s * d) n
    have := Int.emod_nonneg (t + s * d) hn.ne'
    nlinarith
  obtain ⟨⟨h, hh0, hhq, hvh⟩, hlow⟩ := hv
  refine ⟨?_, fun i hi0 hid => ?_⟩
  · rcases min_choice t v with hm | hm
    · rw [hm]
      exact ⟨0, le_refl _, hd, by simp [Int.emod_eq_of_lt ht ht']⟩
    · rw [hm]
      set j := h + 1
      have hv0 : 0 ≤ v := by rw [hvh]; exact Int.emod_nonneg _ hs.ne'
      have hvs : v < s := by rw [hvh]; exact Int.emod_lt_of_pos _ hs
      have hdvd : s ∣ j * n - t + v := by
        have : v ≡ t - n + -n * h [ZMOD s] := by rw [hvh]; exact Int.mod_modEq _ _
        have h2 := (Int.ModEq.dvd this.symm)
        have : j * n - t + v = v - (t - n + -n * h) := by simp only [j]; ring
        rw [this]
        exact h2
      obtain ⟨i, hi⟩ := hdvd
      have hjn : j * n ≤ t + s * d := by
        have : j ≤ q := by simp only [j]; omega
        nlinarith
      refine ⟨i, ?_, ?_, ?_⟩
      · by_contra hc
        push Not at hc
        have : s * i < 0 := by nlinarith
        have : n ≤ j * n := by simp only [j]; nlinarith
        linarith
      · by_contra hc
        push Not at hc
        have : s * (d + 1) ≤ s * i := by nlinarith
        linarith
      · have : t + s * i = v + n * j := by linarith
        rw [this, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hv0 (by linarith)]
  · set j := (t + s * i) / n
    have hdec : n * j + (t + s * i) % n = t + s * i := Int.mul_ediv_add_emod (t + s * i) n
    have hρ0 := Int.emod_nonneg (t + s * i) hn.ne'
    have hρn := Int.emod_lt_of_pos (t + s * i) hn
    have hj0 : 0 ≤ j := Int.ediv_nonneg (by nlinarith) hn.le
    rcases eq_or_lt_of_le hj0 with hj | hj
    · rw [← hj] at hdec
      have : (t + s * i) % n = t + s * i := by linarith
      rw [this]
      exact le_trans (min_le_left _ _) (by nlinarith)
    · have hjq : j ≤ q := Int.ediv_le_ediv hn (by nlinarith)
      have h1 := hlow (j - 1) (by omega) (by omega)
      have h2 : (t - n + -n * (j - 1)) % s = ((t + s * i) % n) % s := by
        have : (t + s * i) % n = (t - n + -n * (j - 1)) + s * i := by linarith
        rw [this, Int.add_mul_emod_self_left]
      refine le_trans (min_le_right _ _) (le_trans h1 ?_)
      rw [h2]
      exact emod_le_self' hρ0 hs

theorem correct (w : ℕ) : ∀ (n a b d : ℤ), 0 < n → n ≤ (2 : ℤ) ^ w → 0 ≤ d →
    Best n a b d (leastRem w n a b d) := by
  induction w with
  | zero =>
    intro n a b d hn hb hd
    have : n = 1 := by simp at hb; omega
    subst this
    refine ⟨⟨0, le_refl _, hd, by simp [leastRem]⟩, fun i _ _ => by simp [leastRem]⟩
  | succ w ih =>
    intro n a b d hn hb hd
    have hr0 : 0 ≤ a % n := Int.emod_nonneg _ hn.ne'
    have hrn : a % n < n := Int.emod_lt_of_pos _ hn
    set r := a % n with hr
    set s := if 2 * r > n then n - r else r with hs
    set t := if 2 * r > n then (b + r * d) % n else b % n with ht
    have hred : ∀ v, Best n s t d v → Best n a b d v := by
      intro v hv
      by_cases hc : 2 * r > n
      · simp only [hs, ht, if_pos hc] at hv
        refine reverse (reduce ?_ ?_ (reduce (a := -a) (b := b + a * d) ?_ ?_ hv))
        · rfl
        · rfl
        · have : -a ≡ -r [ZMOD n] := (Int.mod_modEq a n).symm.neg
          refine this.trans ?_
          show -r % n = (n - r) % n
          rw [show n - r = -r + n * 1 by ring, Int.add_mul_emod_self_left]
        · have : b + a * d ≡ b + r * d [ZMOD n] :=
            ((Int.mod_modEq a n).symm.mul_right d).add_left b
          exact this.trans (Int.mod_modEq _ _).symm
      · simp only [hs, ht, if_neg hc] at hv
        exact reduce (Int.mod_modEq a n).symm (Int.mod_modEq b n).symm hv
    have hs0 : 0 ≤ s := by simp only [hs]; split_ifs <;> omega
    have hs2 : 2 * s ≤ n := by simp only [hs]; split_ifs <;> omega
    have ht0 : 0 ≤ t := by simp only [ht]; split_ifs <;> exact Int.emod_nonneg _ hn.ne'
    have htn : t < n := by simp only [ht]; split_ifs <;> exact Int.emod_lt_of_pos _ hn
    show Best n a b d (if s = 0 ∨ (t + s * d) / n = 0 then t
      else min t (leastRem w s (-n) (t - n) ((t + s * d) / n - 1)))
    apply hred
    split_ifs with hc
    · exact trivial_case hn hs0 ht0 htn hd hc
    · push Not at hc
      have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hc.1)
      have hqp : 0 < (t + s * d) / n :=
        lt_of_le_of_ne (Int.ediv_nonneg (by nlinarith) hn.le) (Ne.symm hc.2)
      refine cross hn hsp (by omega) ht0 htn hd hqp (ih s (-n) (t - n) _ hsp ?_ (by omega))
      rw [pow_succ] at hb
      linarith

theorem final_thm : ∀ (w δ : ℕ) (x l u : ℤ), 0 ≤ l → l ≤ u → u < (2 : ℤ) ^ w →
    Nat.Coprime δ (2 ^ w) →
    Hits ((2 : ℤ) ^ w) δ x l u (first w δ x l u) ∧ first w δ x l u < (2 : ℤ) ^ w ∧
      ∀ j, Hits ((2 : ℤ) ^ w) δ x l u j → first w δ x l u ≤ j := by
  intro w δ x l u hl hlu hu hp
  set n : ℤ := ((2 ^ w : ℕ) : ℤ) with hn_def
  have hn2 : n = (2 : ℤ) ^ w := by simp [hn_def]
  have hn : 0 < n := by rw [hn2]; positivity
  set a : ℤ := Nat.gcdA δ (2 ^ w)
  have hinv : (δ : ℤ) * a ≡ 1 [ZMOD n] := by
    have h := Nat.gcd_eq_gcd_ab δ (2 ^ w)
    rw [hp] at h
    have : (δ : ℤ) * a = 1 - n * Nat.gcdB δ (2 ^ w) := by
      simp only [a, hn_def]; push_cast at h ⊢; linarith
    rw [this]
    show (1 - n * Nat.gcdB δ (2 ^ w)) % n = 1 % n
    rw [sub_eq_add_neg, ← mul_neg, Int.add_mul_emod_self_left]
  have hB := correct w n a ((l - x) * a) (u - l) hn (le_of_eq hn2) (by omega)
  have hfirst : first w δ x l u = leastRem w n a ((l - x) * a) (u - l) := rfl
  rw [hfirst, ← hn2]
  obtain ⟨⟨i, hi0, hid, hk⟩, hlow⟩ := hB
  set k := leastRem w n a ((l - x) * a) (u - l)
  have hk0 : 0 ≤ k := by rw [hk]; exact Int.emod_nonneg _ hn.ne'
  have hkn : k < n := by rw [hk]; exact Int.emod_lt_of_pos _ hn
  -- the residue hit by a value y
  have hit : ∀ y : ℤ, (x + ((y - x) * a % n) * δ) % n = y % n := by
    intro y
    have h1 : (y - x) * a % n ≡ (y - x) * a [ZMOD n] := Int.mod_modEq _ _
    have h2 : x + ((y - x) * a % n) * δ ≡ x + ((y - x) * a) * δ [ZMOD n] :=
      (h1.mul_right _).add_left _
    have h3 : x + ((y - x) * a) * δ = x + (y - x) * ((δ : ℤ) * a) := by ring
    have h4 : x + (y - x) * ((δ : ℤ) * a) ≡ x + (y - x) * 1 [ZMOD n] :=
      (hinv.mul_left _).add_left _
    have h5 : x + ((y - x) * a) * δ ≡ x + (y - x) * 1 [ZMOD n] := h3 ▸ h4
    have := h2.trans h5
    rw [show x + (y - x) * 1 = y by ring] at this
    exact this
  refine ⟨⟨hk0, ?_, ?_⟩, hkn, fun j ⟨hj0, hjl, hju⟩ => ?_⟩
  · have hy : (l - x) * a + a * i = (l + i - x) * a := by ring
    rw [hk, hy, hit, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · have hy : (l - x) * a + a * i = (l + i - x) * a := by ring
    rw [hk, hy, hit, Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · set y := (x + j * δ) % n
    have h1 := hlow (y - l) (by omega) (by omega)
    have hy : (l - x) * a + a * (y - l) = (y - x) * a := by ring
    rw [hy] at h1
    have h2 : (y - x) * a ≡ j [ZMOD n] := by
      have e1 : y ≡ x + j * δ [ZMOD n] := Int.mod_modEq _ _
      have e2 : (y - x) * a ≡ (x + j * δ - x) * a [ZMOD n] := (e1.sub_right x).mul_right a
      refine e2.trans ?_
      have : (x + j * δ - x) * a = j * ((δ : ℤ) * a) := by ring
      rw [this]
      have := hinv.mul_left j
      rwa [mul_one] at this
    rw [h2] at h1
    exact le_trans h1 (emod_le_self' hj0 hn)

end MK284

theorem OMA.solution : type_of% @OMA.S_mo_284804_c2.main := MK284.final_thm
