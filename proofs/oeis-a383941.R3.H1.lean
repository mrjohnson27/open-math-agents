import OMAReductions.R_oeis_a383941_R3
import Mathlib

open OMA.S_oeis_a383941

namespace OMA.P_oeis_a383941_R3

def choices (n : ℕ) : Set ℕ :=
  {m | 1 ≤ m ∧ m ∉ terms n ∧ m.Coprime (a n) ∧ m.Coprime (terms n).sum}

lemma pick (n : ℕ) : a (n + 1) = sInf (choices n) := by
  change (terms n ++ [sInf (choices n)]).getLast?.getD 0 = _
  simp

lemma step (n : ℕ) : terms (n + 1) = terms n ++ [a (n + 1)] := by
  rw [pick]
  rfl

lemma mem_le_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := ih h
      omega

lemma cop_succ_mul {d t : ℕ} (hd : d ∣ t) : (t + 1).Coprime d := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.eq_one_of_dvd_one
  have h := Nat.dvd_sub (Nat.gcd_dvd_left (t + 1) d)
    (dvd_trans (Nat.gcd_dvd_right (t + 1) d) hd)
  simpa using h

lemma selected (n : ℕ) : a (n + 1) ∈ choices n := by
  induction n with
  | zero =>
    rw [pick]
    apply Nat.sInf_mem
    exact ⟨1, by simp [choices, terms]⟩
  | succ n ih =>
    have ha : 1 ≤ a (n + 1) := ih.1
    rw [pick]
    apply Nat.sInf_mem
    let s := (terms (n + 1)).sum
    refine ⟨s * a (n + 1) + 1, Nat.succ_pos _, ?_,
      cop_succ_mul (dvd_mul_left _ _), cop_succ_mul (dvd_mul_right _ _)⟩
    intro h
    have hle : s * a (n + 1) + 1 ≤ s := mem_le_sum h
    have hmul : s ≤ s * a (n + 1) := Nat.le_mul_of_pos_right s ha
    omega

lemma persists {x i j : ℕ} (h : x ∈ terms i) (hij : i ≤ j) : x ∈ terms j := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    rw [step]
    exact List.mem_append.mpr (.inl ih)

lemma eventually_large (b : ℕ) : ∃ N : ℕ, ∀ n ≥ N, b ≤ a (n + 1) := by
  induction b with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hb : ∃ k : ℕ, a (k + 1) = b
    · obtain ⟨k, hk⟩ := hb
      refine ⟨max N (k + 1), fun n hn => ?_⟩
      have hlo := hN n (by omega)
      have hmem : b ∈ terms (k + 1) := by
        rw [step]
        simp [hk]
      have hne : a (n + 1) ≠ b := by
        intro he
        apply (selected n).2.1
        rw [he]
        exact persists hmem (by omega)
      omega
    · refine ⟨N, fun n hn => ?_⟩
      have hlo := hN n hn
      have hne : a (n + 1) ≠ b := fun he => hb ⟨n, he⟩
      omega

lemma missing {p : ℕ} (hp : p.Prime) (h : ∀ n, a n ≠ p) (n : ℕ) :
    p ∉ terms n := by
  induction n with
  | zero => simp [terms, hp.ne_zero]
  | succ n ih =>
    rw [step]
    simp [ih, Ne.symm (h (n + 1))]

lemma no_multiple {p : ℕ} (hp : p.Prime) (h : ∀ n, a n ≠ p) (n : ℕ) :
    ¬ p ∣ a (n + 1) := by
  intro hd
  have hs := selected n
  have hc : p ∈ choices n :=
    ⟨hp.pos, missing hp h n, Nat.Coprime.of_dvd_left hd hs.2.2.1,
      Nat.Coprime.of_dvd_left hd hs.2.2.2⟩
  have hle : a (n + 1) ≤ p := by
    rw [pick]
    exact Nat.sInf_le hc
  exact h (n + 1) (Nat.le_antisymm hle (Nat.le_of_dvd hs.1 hd))

end OMA.P_oeis_a383941_R3

open OMA.P_oeis_a383941_R3 in
theorem OMA.solution : OMA.R_oeis_a383941_R3.H1 := by
  unfold OMA.R_oeis_a383941_R3.H1
  intro p hp
  by_contra h
  push Not at h
  obtain ⟨N, hN⟩ := eventually_large (p + 1)
  have blocked : ∀ n ≥ N, p ∣ (terms (n + 1)).sum := by
    intro n hn
    by_contra hd
    have hc : p ∈ choices (n + 1) :=
      ⟨hp.pos, missing hp h _, hp.coprime_iff_not_dvd.mpr (no_multiple hp h n),
        hp.coprime_iff_not_dvd.mpr hd⟩
    have hle : a (n + 1 + 1) ≤ p := by
      rw [pick]
      exact Nat.sInf_le hc
    have hgt := hN (n + 1) (by omega)
    omega
  have h₁ := blocked N le_rfl
  have h₂ := blocked (N + 1) (by omega)
  rw [step (N + 1), List.sum_append, List.sum_singleton] at h₂
  apply no_multiple hp h (N + 1)
  simpa using Nat.dvd_sub h₂ h₁