import OMAReductions.R_oeis_a190638_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Proof oeis-a190638.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1:
-- Vacuous: for every m ∈ (300, 600] with m % 4 = 3,
-- 2^(3 * m * (6 * m - 1)) % (6 * m - 1) ≠ 6 * m - 2,
-- contradicting (2 : ZMod (6 * m - 1))^(3 * m * (6 * m - 1)) = -1.
-- Agent: Antigravity
-- Model: Gemini

private def powMod (M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % M
  | fuel + 1, b, e =>
    if e = 0 then 1 % M
    else
      let half := powMod M fuel ((b * b) % M) (e / 2)
      if e % 2 = 1 then (b * half) % M else half

private lemma powMod_eq (M : ℕ) :
    ∀ fuel b e, e < 2 ^ fuel → powMod M fuel b e = b ^ e % M
  | 0, b, e, he => by
    have : e = 0 := by simp at he; omega
    subst this
    simp [powMod]
  | fuel + 1, b, e, he => by
    unfold powMod
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he; omega
      have ih := powMod_eq M fuel ((b * b) % M) (e / 2) hlt
      have hhalf : powMod M fuel ((b * b) % M) (e / 2) = b ^ (2 * (e / 2)) % M := by
        rw [ih, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases h1 : e % 2 = 1
      · simp only [h1, ↓reduceIte]
        rw [hhalf, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ']
        congr 2; omega
      · simp only [h1, ↓reduceIte]
        rw [hhalf]
        congr 2; omega

private lemma no_cand :
    ∀ i : Fin 75,
      powMod (6 * (303 + 4 * i.val) - 1) 23 2
        (3 * (303 + 4 * i.val) * (6 * (303 + 4 * i.val) - 1)) ≠
        6 * (303 + 4 * i.val) - 2 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a190638_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi _ _ _ _ h4 _ _ _ hpow _
  have hM1 : 1 ≤ 6 * m - 1 := by omega
  have hneg : (((6 * m - 2 : ℕ) : ZMod (6 * m - 1))) = -1 := by
    have hsub : 6 * m - 2 = (6 * m - 1) - 1 := by omega
    rw [hsub, Nat.cast_sub hM1, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hcast :
      ((2 ^ (3 * m * (6 * m - 1)) : ℕ) : ZMod (6 * m - 1)) =
        ((6 * m - 2 : ℕ) : ZMod (6 * m - 1)) := by
    rw [hneg]
    simpa using hpow
  have hmod :
      2 ^ (3 * m * (6 * m - 1)) % (6 * m - 1) = (6 * m - 2) % (6 * m - 1) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
  rw [Nat.mod_eq_of_lt (by omega : 6 * m - 2 < 6 * m - 1)] at hmod
  have he_lt : 3 * m * (6 * m - 1) < 2 ^ 23 := by
    have : 6 * m - 1 ≤ 3600 := by omega
    nlinarith
  have hpm := powMod_eq (6 * m - 1) 23 2 (3 * m * (6 * m - 1)) he_lt
  rw [hmod] at hpm
  have hbad := no_cand ⟨(m - 303) / 4, by omega⟩
  have hm_eq : 303 + 4 * ((m - 303) / 4) = m := by omega
  rw [hm_eq] at hbad
  exact hbad hpm
