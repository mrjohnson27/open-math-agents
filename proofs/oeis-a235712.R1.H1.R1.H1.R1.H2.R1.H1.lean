import OMAReductions.R_oeis_a235712_R1_H1_R1_H1_R1_H2_R1

-- Proof oeis-a235712.R1.H1.R1.H1.R1.H2.R1.H1:
-- Among all primes q in (300, 600] with q % 5 = 1, only 10 primes exist:
-- {311, 331, 401, 421, 431, 461, 491, 521, 541, 571}.
-- 311, 401, 431, 521 contradict not IsSquare (2 : ZMod q);
-- 541, 571 contradict IsSquare (33 : ZMod q) via Euler criterion;
-- 331, 421, 461 contradict IsSquare (129 : ZMod q) via Euler criterion;
-- 491 is witnessed by a = 3 (487 prime, jacobiSym 9 491 = 1).

namespace OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1

private def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, b, n =>
    if n = 0 then 1
    else
      let half := powModAux m fuel ((b * b) % m) (n / 2)
      if n % 2 = 1 then (b * half) % m else half

private lemma powModAux_spec (m : ℕ) :
    ∀ fuel b n, n < 2 ^ fuel → (powModAux m fuel b n : ZMod m) = (b : ZMod m) ^ n
  | 0, b, n, hn => by
    have : n = 0 := by simp at hn; omega
    subst this; simp [powModAux]
  | fuel + 1, b, n, hn => by
    unfold powModAux
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : n / 2 < 2 ^ fuel := by
        rw [pow_succ] at hn; omega
      have ih := powModAux_spec m fuel ((b * b) % m) (n / 2) hlt
      have hmod : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
        rw [ZMod.natCast_mod]; push_cast; rfl
      by_cases h1 : n % 2 = 1
      · simp only [h1, ↓reduceIte]
        rw [ZMod.natCast_mod, Nat.cast_mul, ih, hmod, ← sq, ← pow_mul, ← pow_succ']
        congr 1; omega
      · simp only [h1, ↓reduceIte]
        rw [ih, hmod, ← sq, ← pow_mul]
        congr 1; omega

private lemma not_isSquare_of_powMod {q a r : ℕ} [Fact q.Prime]
    (ha : (a : ZMod q) ≠ 0) (hqodd : Odd q)
    (hpm : powModAux q 9 a ((q - 1) / 2) = r) (hlt : (q - 1) / 2 < 2 ^ 9)
    (hr : (r : ZMod q) ≠ 1) :
    ¬ IsSquare (a : ZMod q) := by
  rintro ⟨x, hx⟩
  have hx0 : x ≠ 0 := by
    intro h0; apply ha; rw [hx, h0, zero_mul]
  have heq : 2 * ((q - 1) / 2) = q - 1 := by
    obtain ⟨k, rfl⟩ := hqodd; omega
  have h1 : (a : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [hx, ← sq, ← pow_mul, heq, ZMod.pow_card_sub_one_eq_one hx0]
  have h2 := powModAux_spec q 9 a ((q - 1) / 2) hlt
  rw [hpm, h1] at h2
  exact hr h2

private def hasSmallDiv (k : ℕ) : Bool :=
  (List.range 25).any fun d => 2 ≤ d && d < k && k % d == 0

private lemma hasSmallDiv_spec {k : ℕ} (h : hasSmallDiv k = true) :
    ∃ d : ℕ, 2 ≤ d ∧ d < k ∧ d ∣ k := by
  unfold hasSmallDiv at h
  rw [List.any_eq_true] at h
  obtain ⟨d, _, hd⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  exact ⟨d, hd.1.1, hd.1.2, Nat.dvd_of_mod_eq_zero hd.2⟩

private def okK (k : ℕ) : Bool :=
  !(k % 5 == 1) ||
  (k ∈ ([311, 331, 401, 421, 431, 461, 491, 521, 541, 571] : List ℕ)) ||
  hasSmallDiv k

private lemma cov0 : (List.range 100).all (fun i => okK (i + 301)) = true := by decide
private lemma cov1 : (List.range 100).all (fun i => okK (i + 401)) = true := by decide
private lemma cov2 : (List.range 100).all (fun i => okK (i + 501)) = true := by decide

private lemma primes_mod5_300_600 {q : ℕ} (hlo : 300 < q) (hhi : q ≤ 600) (hq : q.Prime)
    (h5 : q % 5 = 1) :
    q ∈ ([311, 331, 401, 421, 431, 461, 491, 521, 541, 571] : List ℕ) := by
  have hk : okK q = true := by
    by_cases h1 : q < 401
    · have := List.all_eq_true.mp cov0 (q - 301) (List.mem_range.mpr (by omega))
      simpa [show q - 301 + 301 = q by omega] using this
    · by_cases h2 : q < 501
      · have := List.all_eq_true.mp cov1 (q - 401) (List.mem_range.mpr (by omega))
        simpa [show q - 401 + 401 = q by omega] using this
      · have := List.all_eq_true.mp cov2 (q - 501) (List.mem_range.mpr (by omega))
        simpa [show q - 501 + 501 = q by omega] using this
  unfold okK at hk
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq] at hk
  rcases hk with (hbad | hmem) | hdiv
  · omega
  · exact hmem
  · obtain ⟨d, hd2, hdl, hdvd⟩ := hasSmallDiv_spec hdiv
    rcases hq.eq_one_or_self_of_dvd d hdvd with h1 | hs <;> omega

private lemma zmod_ne_one_of_nat {q r : ℕ} (h : ¬ r ≡ 1 [MOD q]) : (r : ZMod q) ≠ 1 := fun heq =>
  h ((ZMod.natCast_eq_natCast_iff r 1 q).mp (by simpa using heq))

private lemma zmod_two_eq_sq {q s : ℕ} (h : 2 ≡ s * s [MOD q]) :
    (2 : ZMod q) = (s : ZMod q) * (s : ZMod q) := by
  have := (ZMod.natCast_eq_natCast_iff 2 (s * s) q).mpr h
  simpa [Nat.cast_mul] using this

private lemma zmod_ne_zero_of_nat {q a : ℕ} (h : ¬ q ∣ a) : (a : ZMod q) ≠ 0 := fun heq =>
  h ((ZMod.natCast_eq_zero_iff a q).mp heq)

end OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a235712_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro q hlo hhi hq _ h5 hn2 h33 h129 _
  have hmem := OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.primes_mod5_300_600 hlo hhi hq h5
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd ⟨(66 : ZMod 311), OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_two_eq_sq (by decide)⟩ hn2
  · exact absurd h129 (@OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.not_isSquare_of_powMod 331 129 330 ⟨hq⟩ (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_zero_of_nat (by decide)) (by decide) (by rfl) (by decide) (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_one_of_nat (by decide)))
  · exact absurd ⟨(53 : ZMod 401), OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_two_eq_sq (by decide)⟩ hn2
  · exact absurd h129 (@OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.not_isSquare_of_powMod 421 129 420 ⟨hq⟩ (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_zero_of_nat (by decide)) (by decide) (by rfl) (by decide) (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_one_of_nat (by decide)))
  · exact absurd ⟨(188 : ZMod 431), OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_two_eq_sq (by decide)⟩ hn2
  · exact absurd h129 (@OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.not_isSquare_of_powMod 461 129 460 ⟨hq⟩ (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_zero_of_nat (by decide)) (by decide) (by rfl) (by decide) (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_one_of_nat (by decide)))
  · refine ⟨3, by decide, by omega, Or.inr ⟨by norm_num, by norm_num⟩⟩
  · exact absurd ⟨(249 : ZMod 521), OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_two_eq_sq (by decide)⟩ hn2
  · exact absurd h33 (@OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.not_isSquare_of_powMod 541 33 540 ⟨hq⟩ (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_zero_of_nat (by decide)) (by decide) (by rfl) (by decide) (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_one_of_nat (by decide)))
  · exact absurd h33 (@OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.not_isSquare_of_powMod 571 33 570 ⟨hq⟩ (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_zero_of_nat (by decide)) (by decide) (by rfl) (by decide) (OMA.P_oeis_a235712_R1_H1_R1_H1_R1_H2_R1_H1.zmod_ne_one_of_nat (by decide)))
