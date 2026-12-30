import OMAReductions.R_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1

namespace OMA.P_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a166945

private def okAt (n val d : ℕ) : Bool :=
  (n != 663 || d == 661) &&
  (n != 1320 || val == 2640) &&
  (n != 1323 || d == 1321) &&
  (!(1000 < n && n < 1323) || d ≤ 661) &&
  (!(1323 < n && n ≤ 2000) || d ≤ 1321)

private def scan (cur val : ℕ) : ℕ → Bool
  | 0 => true
  | rem + 1 =>
    let n := cur + 1
    let d := Nat.gcd (if n % 2 = 0 then n else n - 2) val
    let nextVal := val + d
    okAt n nextVal d && scan n nextVal rem

private lemma scan_ok : ∀ (rem cur val : ℕ), 1 ≤ cur → val = a cur →
    scan cur val rem = true →
    ∀ k, cur < k → k ≤ cur + rem → okAt k (a k) (diff k) = true
  | 0, _, _, _, _, _, _, hlo, hhi => by omega
  | rem + 1, cur, val, hcur, hval, hscan, k, hlo, hhi => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hcur
    have hn_eq : a (m + 1 + 1) =
        val + Nat.gcd (if (m + 1 + 1) % 2 = 0 then m + 1 + 1 else m + 1 + 1 - 2) val := by
      change a (m + 2) = _
      rw [a, ← hval]
      congr 2
      by_cases he : (m + 2) % 2 = 0
      · rw [if_pos (Nat.even_iff.mpr he), if_pos he]
      · rw [if_neg (mt Nat.even_iff.mp he), if_neg he]
        omega
    have hd_eq : diff (m + 1 + 1) =
        Nat.gcd (if (m + 1 + 1) % 2 = 0 then m + 1 + 1 else m + 1 + 1 - 2) val := by
      unfold diff
      rw [hn_eq]
      change val + _ - a (m + 1) = _
      rw [← hval]
      omega
    unfold scan at hscan
    simp only [Bool.and_eq_true] at hscan
    by_cases hk : k = m + 1 + 1
    · subst hk
      rw [hn_eq, hd_eq]
      exact hscan.1
    · exact scan_ok rem (m + 1 + 1) _ (by omega) hn_eq.symm hscan.2 k (by omega) (by omega)

private lemma scan_valid : scan 1 2 1999 = true := by decide +kernel

private lemma all_ok : ∀ k, 1 < k → k ≤ 2000 → okAt k (a k) (diff k) = true :=
  scan_ok 1999 1 2 le_rfl rfl scan_valid

private lemma hd663 : diff 663 = 661 := by
  have h := all_ok 663 (by omega) (by omega)
  unfold okAt at h
  simp only [Bool.and_eq_true] at h
  have hA := h.1.1.1.1
  simp at hA
  exact hA

private lemma ha1320 : a 1320 = 2640 := by
  have h := all_ok 1320 (by omega) (by omega)
  unfold okAt at h
  simp only [Bool.and_eq_true] at h
  have hB := h.1.1.1.2
  simp at hB
  exact hB

private lemma hd1323 : diff 1323 = 1321 := by
  have h := all_ok 1323 (by omega) (by omega)
  unfold okAt at h
  simp only [Bool.and_eq_true] at h
  have hC := h.1.1.2
  simp at hC
  exact hC

private lemma hlt1323 {n : ℕ} (h1 : 1000 < n) (h2 : n < 1323) : diff n ≤ 661 := by
  have h := all_ok n (by omega) (by omega)
  unfold okAt at h
  simp only [Bool.and_eq_true] at h
  have hD := h.1.2
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at hD
  rcases hD with (h1' | h2') | hle
  · omega
  · omega
  · exact hle

private lemma hgt1323 {n : ℕ} (h1 : 1323 < n) (h2 : n ≤ 2000) : diff n ≤ 1321 := by
  have h := all_ok n (by omega) h2
  unfold okAt at h
  simp only [Bool.and_eq_true] at h
  have hE := h.2
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not] at hE
  rcases hE with (h1' | h2') | hle
  · omega
  · omega
  · exact hle

end OMA.P_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hrec _
  have hneq : n = 1323 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := OMA.P_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.hd663
      have h2 := OMA.P_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.hlt1323 hlo hlt
      have h3 := hrec 663 (by omega) (by omega)
      omega
    · have h1 := OMA.P_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.hd1323
      have h2 := OMA.P_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.hgt1323 hgt hhi
      have h3 := hrec 1323 (by omega) hgt
      omega
  have ha := OMA.P_oeis_a166945_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.ha1320
  exact ⟨1320, by decide, by omega, by omega⟩
