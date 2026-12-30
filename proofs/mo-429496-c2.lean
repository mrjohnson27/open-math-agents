import OMAStatements.S_mo_429496_c2
import Mathlib

open OMA.S_mo_429496_c2 Filter Topology

namespace OMA.P_mo_429496_c2

/-- The odd power `t ↦ sign t * |t| ^ q`. -/
noncomputable def phi (q t : ℝ) : ℝ := if 0 ≤ t then t ^ q else -((-t) ^ q)

/-- `p⁻¹` times the derivative of `cost`, with `q = p - 1`. -/
noncomputable def G {N : ℕ} (xs : Fin N → ℝ) (q x : ℝ) : ℝ := ∑ i, phi q (x - xs i)

lemma phi_neg (q t : ℝ) (ht : t ≠ 0) : phi q (-t) = -phi q t := by
  unfold phi
  rcases lt_or_gt_of_ne ht with h | h
  · rw [if_pos (by linarith), if_neg (by linarith)]; ring
  · rw [if_neg (by linarith), if_pos h.le, neg_neg]

lemma phi_pos {q t : ℝ} (ht : 0 < t) : phi q t = t ^ q := by simp [phi, ht.le]

lemma phi_negv {q t : ℝ} (ht : t < 0) : phi q t = -((-t) ^ q) := by
  simp [phi, not_le.mpr ht]

lemma phi_zero {q : ℝ} (hq : 0 < q) : phi q 0 = 0 := by
  simp [phi, Real.zero_rpow hq.ne']

lemma phi_nonneg {q t : ℝ} (ht : 0 ≤ t) : 0 ≤ phi q t := by
  rw [phi, if_pos ht]; exact Real.rpow_nonneg ht q

lemma phi_nonpos {q t : ℝ} (hq : 0 < q) (ht : t ≤ 0) : phi q t ≤ 0 := by
  unfold phi
  split_ifs with h
  · have : t = 0 := le_antisymm ht h
    subst this
    simp [Real.zero_rpow hq.ne']
  · have := Real.rpow_nonneg (by linarith : (0:ℝ) ≤ -t) q
    linarith

lemma phi_strictMono {q : ℝ} (hq : 0 < q) : StrictMono (phi q) := by
  intro a b hab
  rcases le_or_gt 0 a with ha | ha
  · rw [phi_pos (lt_of_le_of_lt ha hab)]
    rcases eq_or_lt_of_le ha with h0 | h0
    · subst h0; rw [phi_zero hq]; exact Real.rpow_pos_of_pos hab q
    · rw [phi_pos h0]; exact Real.rpow_lt_rpow h0.le hab hq
  · rw [phi_negv ha]
    rcases lt_or_ge b 0 with hb | hb
    · rw [phi_negv hb]
      have := Real.rpow_lt_rpow (by linarith : (0:ℝ) ≤ -b) (by linarith : -b < -a) hq
      linarith
    · have h1 := phi_nonneg (q := q) hb
      have h2 := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < -a) q
      linarith

lemma phi_continuous {q : ℝ} (hq : 0 < q) : Continuous (phi q) := by
  have h1 : Continuous fun t : ℝ => t ^ q := Real.continuous_rpow_const hq.le
  have h2 : Continuous fun t : ℝ => -((-t) ^ q) := (h1.comp continuous_neg).neg
  have : phi q = fun t => if 0 ≤ t then t ^ q else -((-t) ^ q) := rfl
  rw [this]
  refine Continuous.if_le h1 h2 continuous_const continuous_id ?_
  intro t ht
  have ht' : t = 0 := by simpa using ht.symm
  subst ht'
  show (0:ℝ) ^ q = -((-0:ℝ) ^ q)
  rw [neg_zero, Real.zero_rpow hq.ne', neg_zero]

/-- Tangent line inequality for `|t| ^ p`, `t > 0`. -/
lemma tangent_pos {p : ℝ} (hp : 1 < p) {s t : ℝ} (ht : 0 < t) (hst : s ≠ t) :
    |t| ^ p + p * phi (p - 1) t * (s - t) < |s| ^ p := by
  rw [phi_pos ht, abs_of_pos ht]
  have htp : t ^ p = t ^ (p - 1) * t := by
    rw [← Real.rpow_add_one ht.ne']; ring_nf
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have hu : -1 ≤ s / t - 1 := by
      have : 0 ≤ s / t := div_nonneg hs ht.le
      linarith
    have hu' : s / t - 1 ≠ 0 := by
      intro h
      apply hst
      have : s / t = 1 := by linarith
      field_simp at this
      exact this
    have hb := one_add_mul_self_lt_rpow_one_add hu hu' hp
    have e1 : (1 + (s / t - 1)) = s / t := by ring
    rw [e1, Real.div_rpow hs ht.le] at hb
    have htpos : 0 < t ^ p := Real.rpow_pos_of_pos ht p
    have := mul_lt_mul_of_pos_left hb htpos
    rw [mul_div_cancel₀ _ htpos.ne'] at this
    have e2 : t ^ p * (1 + p * (s / t - 1)) = t ^ p + p * (t ^ (p - 1)) * (s - t) := by
      rw [htp]; field_simp
    linarith
  · have hpos : 0 < |s| ^ p := Real.rpow_pos_of_pos (abs_pos.mpr hs.ne) p
    have hq : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
    have : t ^ p + p * t ^ (p - 1) * (s - t) = t ^ (p - 1) * ((1 - p) * t + p * s) := by
      rw [htp]; ring
    rw [this]
    have : (1 - p) * t + p * s < 0 := by nlinarith
    nlinarith

/-- Tangent line inequality for `|t| ^ p`. -/
lemma tangent_lt {p : ℝ} (hp : 1 < p) {s t : ℝ} (hst : s ≠ t) :
    |t| ^ p + p * phi (p - 1) t * (s - t) < |s| ^ p := by
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have := tangent_pos hp (s := -s) (t := -t) (by linarith) (fun h => hst (by linarith))
    rw [abs_neg, abs_neg, phi_neg _ _ ht.ne] at this
    have e : -phi (p - 1) t * (-s - -t) = phi (p - 1) t * (s - t) := by ring
    linarith [show p * -phi (p - 1) t * (-s - -t) = p * (phi (p - 1) t * (s - t)) by ring]
  · subst ht
    rw [phi_zero (by linarith), abs_zero, Real.zero_rpow (by linarith)]
    simp only [mul_zero, zero_mul, add_zero]
    exact Real.rpow_pos_of_pos (abs_pos.mpr (by simpa using hst)) p
  · exact tangent_pos hp ht hst


section basic
variable {n : ℕ} (xs : Fin (n + 1) → ℝ)

/-- The smallest datum. -/
noncomputable def lo : ℝ := Finset.univ.inf' Finset.univ_nonempty xs
/-- The largest datum. -/
noncomputable def hi : ℝ := Finset.univ.sup' Finset.univ_nonempty xs

lemma lo_le (i : Fin (n + 1)) : lo xs ≤ xs i := Finset.inf'_le xs (Finset.mem_univ i)
lemma le_hi (i : Fin (n + 1)) : xs i ≤ hi xs := Finset.le_sup' xs (Finset.mem_univ i)
lemma lo_le_hi : lo xs ≤ hi xs := (lo_le xs 0).trans (le_hi xs 0)

lemma cost_gt {p : ℝ} (hp : 1 < p) {x y : ℝ} (hxy : y ≠ x) :
    cost xs p x + p * G xs (p - 1) x * (y - x) < cost xs p y := by
  unfold cost G
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  have h := tangent_lt hp (s := y - xs i) (t := x - xs i) (by intro h; apply hxy; linarith)
  have e : y - xs i - (x - xs i) = y - x := by ring
  rw [e] at h
  linarith

lemma G_cont {q : ℝ} (hq : 0 < q) : Continuous (G xs q) :=
  continuous_finsetSum _ fun _ _ => (phi_continuous hq).comp (continuous_id.sub continuous_const)

lemma G_strictMono {q : ℝ} (hq : 0 < q) : StrictMono (G xs q) := fun a b h =>
  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
    phi_strictMono hq (by linarith)

lemma exists_root {q : ℝ} (hq : 0 < q) : ∃ x, x ∈ Set.Icc (lo xs) (hi xs) ∧ G xs q x = 0 := by
  have h1 : G xs q (lo xs) ≤ 0 :=
    Finset.sum_nonpos fun i _ => phi_nonpos hq (by linarith [lo_le xs i])
  have h2 : 0 ≤ G xs q (hi xs) :=
    Finset.sum_nonneg fun i _ => phi_nonneg (by linarith [le_hi xs i])
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc (lo_le_hi xs) (G_cont xs hq).continuousOn
    ⟨h1, h2⟩
  exact ⟨x, hx, hx0⟩

/-- The minimizer for `1 < p`, as the root of `G`. -/
noncomputable def mr (p : ℝ) : ℝ :=
  if h : 1 < p then (exists_root xs (sub_pos.mpr h)).choose else 0

lemma mr_spec {p : ℝ} (hp : 1 < p) :
    mr xs p ∈ Set.Icc (lo xs) (hi xs) ∧ G xs (p - 1) (mr xs p) = 0 := by
  unfold mr
  rw [dif_pos hp]
  exact (exists_root xs (sub_pos.mpr hp)).choose_spec

lemma mr_min {p : ℝ} (hp : 1 < p) : Minimizes xs p (mr xs p) := by
  intro y
  rcases eq_or_ne y (mr xs p) with h | h
  · rw [h]
  · have := cost_gt xs hp h
    rw [(mr_spec xs hp).2] at this
    linarith

lemma min_unique {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : Minimizes xs p x) : x = mr xs p := by
  by_contra h
  have h1 := cost_gt xs hp h
  rw [(mr_spec xs hp).2] at h1
  have := hx (mr xs p)
  linarith

lemma root_between {q r u v : ℝ} (hq : 0 < q) (hr : G xs q r = 0) (hu : G xs q u < 0)
    (hv : 0 < G xs q v) : u < r ∧ r < v :=
  ⟨(G_strictMono xs hq).lt_iff_lt.mp (by rw [hr]; exact hu),
    (G_strictMono xs hq).lt_iff_lt.mp (by rw [hr]; exact hv)⟩

lemma phi_one (t : ℝ) : phi 1 t = t := by
  unfold phi; split_ifs <;> simp [Real.rpow_one]

lemma mr_two : mr xs 2 = (∑ i, xs i) / (n + 1) := by
  have hq : (0 : ℝ) < 2 - 1 := by norm_num
  have h1 := (mr_spec xs (by norm_num : (1 : ℝ) < 2)).2
  have h2 : G xs (2 - 1) ((∑ i, xs i) / (n + 1)) = 0 := by
    norm_num only [G, phi_one]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
    ring
  exact (G_strictMono xs hq).injective (h1.trans h2.symm)

lemma phi_cont_q (t : ℝ) {q0 : ℝ} (hq0 : 0 < q0) : ContinuousAt (fun q => phi q t) q0 := by
  unfold phi
  split_ifs
  · exact Real.continuousAt_const_rpow' hq0.ne'
  · exact (Real.continuousAt_const_rpow' hq0.ne').neg

lemma G_cont_q (x : ℝ) {q0 : ℝ} (hq0 : 0 < q0) : ContinuousAt (fun q => G xs q x) q0 := by
  unfold G
  exact tendsto_finsetSum _ fun i _ => phi_cont_q (x - xs i) hq0

lemma mr_continuousOn : ContinuousOn (mr xs) (Set.Ioi 1) := by
  intro p0 hp0
  have hp0 : 1 < p0 := hp0
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hq0 : 0 < p0 - 1 := by linarith
  set m0 := mr xs p0
  have hr0 := (mr_spec xs hp0).2
  have hplus : 0 < G xs (p0 - 1) (m0 + ε) := by
    rw [← hr0]; exact G_strictMono xs hq0 (by linarith)
  have hminus : G xs (p0 - 1) (m0 - ε) < 0 := by
    rw [← hr0]; exact G_strictMono xs hq0 (by linarith)
  have c1 : ContinuousAt (fun p => G xs (p - 1) (m0 + ε)) p0 :=
    (G_cont_q xs (m0 + ε) hq0).comp (f := fun p : ℝ => p - 1) (continuousAt_id.sub continuousAt_const)
  have c2 : ContinuousAt (fun p => G xs (p - 1) (m0 - ε)) p0 :=
    (G_cont_q xs (m0 - ε) hq0).comp (f := fun p : ℝ => p - 1) (continuousAt_id.sub continuousAt_const)
  filter_upwards [c1.eventually (lt_mem_nhds hplus), c2.eventually (gt_mem_nhds hminus),
    lt_mem_nhds hp0] with p h1 h2 h3
  have hb := root_between xs (sub_pos.mpr h3) (mr_spec xs h3).2 h2 h1
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hb.1, hb.2]

end basic


lemma phi_neg' {q : ℝ} (hq : 0 < q) (t : ℝ) : phi q (-t) = -phi q t := by
  rcases eq_or_ne t 0 with h | h
  · subst h; rw [neg_zero, phi_zero hq, neg_zero]
  · exact phi_neg q t h

lemma phi_ge {q B t : ℝ} (hq : 0 < q) (hB : 0 ≤ B) (ht : -B ≤ t) : -(B ^ q) ≤ phi q t := by
  rcases le_or_gt 0 t with h | h
  · have := phi_nonneg (q := q) h
    have := Real.rpow_nonneg hB q
    linarith
  · rw [phi_negv h]
    have := Real.rpow_le_rpow (by linarith) (by linarith : -t ≤ B) hq.le
    linarith

/-- Eventually as `q → ∞`, a sum of odd powers with one big positive value is positive. -/
lemma sum_phi_pos_eventually {n : ℕ} (t : Fin (n + 1) → ℝ) (i0 : Fin (n + 1)) {A B : ℝ}
    (hB : 0 ≤ B) (hAB : B < A) (h0 : t i0 = A) (hall : ∀ i, -B ≤ t i) :
    ∀ᶠ q : ℝ in atTop, 0 < ∑ i, phi q (t i) := by
  have hA : 0 < A := lt_of_le_of_lt hB hAB
  have key : ∀ᶠ q : ℝ in atTop, (n : ℝ) * B ^ q < A ^ q := by
    rcases eq_or_lt_of_le hB with hB0 | hB0
    · subst hB0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
      rw [Real.zero_rpow hq.ne', mul_zero]
      exact Real.rpow_pos_of_pos hA q
    · have h1 : 1 < A / B := by rw [lt_div_iff₀ hB0]; linarith
      have ht := tendsto_rpow_atTop_of_base_gt_one _ h1
      filter_upwards [ht.eventually_gt_atTop (n : ℝ)] with q hq
      rw [Real.div_rpow hA.le hB, lt_div_iff₀ (Real.rpow_pos_of_pos hB0 q)] at hq
      exact hq
  filter_upwards [key, eventually_gt_atTop (0 : ℝ)] with q hk hq
  have hsum : phi q (t i0) + B ^ q ≤ ∑ i, (phi q (t i) + B ^ q) :=
    Finset.single_le_sum (f := fun i => phi q (t i) + B ^ q)
      (fun i _ => by linarith [phi_ge hq hB (hall i)]) (Finset.mem_univ i0)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, h0, phi_pos hA] at hsum
  push_cast at hsum
  nlinarith

section infty
variable {n : ℕ} (xs : Fin (n + 1) → ℝ)

lemma G_eventually_pos_top {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, 0 < G xs (p - 1) ((lo xs + hi xs) / 2 + ε) := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty xs
  have hlh := lo_le_hi xs
  have h := sum_phi_pos_eventually (fun i => (lo xs + hi xs) / 2 + ε - xs i) i0
    (A := (hi xs - lo xs) / 2 + ε) (B := max ((hi xs - lo xs) / 2 - ε) 0)
    (le_max_right _ _) (max_lt (by linarith) (by linarith))
    (by simp only [← hi0]; unfold lo; ring)
    (fun i => by have := le_hi xs i; have := le_max_left ((hi xs - lo xs) / 2 - ε) 0; linarith)
  exact (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).eventually h
    |>.mono fun p hp => by simpa [G, sub_eq_add_neg] using hp

lemma G_eventually_neg_top {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in atTop, G xs (p - 1) ((lo xs + hi xs) / 2 - ε) < 0 := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty xs
  have hlh := lo_le_hi xs
  have h := sum_phi_pos_eventually (fun i => xs i - ((lo xs + hi xs) / 2 - ε)) i0
    (A := (hi xs - lo xs) / 2 + ε) (B := max ((hi xs - lo xs) / 2 - ε) 0)
    (le_max_right _ _) (max_lt (by linarith) (by linarith))
    (by simp only [← hi0]; unfold hi; ring)
    (fun i => by have := lo_le xs i; have := le_max_left ((hi xs - lo xs) / 2 - ε) 0; linarith)
  have hq := (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).eventually
    (h.and (eventually_gt_atTop (0 : ℝ)))
  filter_upwards [hq] with p hp
  obtain ⟨hp1, hp2⟩ := hp
  simp only [id, ← sub_eq_add_neg] at hp1 hp2
  unfold G
  have : ∑ i, phi (p - 1) ((lo xs + hi xs) / 2 - ε - xs i) =
      -∑ i, phi (p - 1) (xs i - ((lo xs + hi xs) / 2 - ε)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← phi_neg' hp2]; ring_nf
  rw [this]; linarith

lemma mr_tendsto_top : Tendsto (mr xs) atTop (𝓝 ((lo xs + hi xs) / 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [G_eventually_pos_top xs (half_pos hε), G_eventually_neg_top xs (half_pos hε),
    eventually_gt_atTop (1 : ℝ)] with p h1 h2 h3
  have hb := root_between xs (sub_pos.mpr h3) (mr_spec xs h3).2 h2 h1
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hb.1, hb.2]

/-- The largest distance to the data. -/
noncomputable def D (y : ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i => |y - xs i|

lemma D_ge (y : ℝ) : (hi xs - lo xs) / 2 + |y - (lo xs + hi xs) / 2| ≤ D xs y := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty xs
  obtain ⟨i1, -, hi1⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty xs
  have h0 : |y - xs i0| ≤ D xs y := Finset.le_sup' (fun i => |y - xs i|) (Finset.mem_univ i0)
  have h1 : |y - xs i1| ≤ D xs y := Finset.le_sup' (fun i => |y - xs i|) (Finset.mem_univ i1)
  have e0 : xs i0 = lo xs := hi0.symm
  have e1 : xs i1 = hi xs := hi1.symm
  rw [e0] at h0; rw [e1] at h1
  have := lo_le_hi xs
  rcases le_total y ((lo xs + hi xs) / 2) with h | h
  · rw [abs_of_nonpos (by linarith)]
    rw [abs_of_nonpos (by linarith)] at h1
    linarith
  · rw [abs_of_nonneg (by linarith)]
    rw [abs_of_nonneg (by linarith)] at h0
    linarith

lemma D_mid : D xs ((lo xs + hi xs) / 2) ≤ (hi xs - lo xs) / 2 := by
  apply Finset.sup'_le
  intro i _
  have := lo_le xs i; have := le_hi xs i
  rw [abs_le]; constructor <;> linarith

lemma D_min_iff (y : ℝ) : (∀ z, D xs y ≤ D xs z) ↔ y = (lo xs + hi xs) / 2 := by
  constructor
  · intro h
    have h1 := h ((lo xs + hi xs) / 2)
    have h2 := D_ge xs y
    have h3 := D_mid xs
    have : |y - (lo xs + hi xs) / 2| ≤ 0 := by linarith
    have := abs_nonpos_iff.mp this
    linarith
  · rintro rfl z
    have h2 := D_ge xs z
    have h3 := D_mid xs
    linarith [abs_nonneg (z - (lo xs + hi xs) / 2)]

end infty


section median
variable {n : ℕ} (xs : Fin (n + 1) → ℝ)

/-- Number of data `≤ d`. -/
noncomputable def cle (d : ℝ) : ℕ := (Finset.univ.filter fun i => xs i ≤ d).card
/-- Number of data `< d`. -/
noncomputable def clt (d : ℝ) : ℕ := (Finset.univ.filter fun i => xs i < d).card

/-- Data values `d` with at least half the data `≤ d`. -/
noncomputable def Aset : Finset ℝ :=
  (Finset.univ.image xs).filter fun d => n + 1 ≤ 2 * cle xs d
/-- Data values `d` with more than half the data `≤ d`. -/
noncomputable def Bset : Finset ℝ :=
  (Finset.univ.image xs).filter fun d => n + 1 < 2 * cle xs d

lemma cle_hi : cle xs (hi xs) = n + 1 := by
  unfold cle
  rw [Finset.filter_true_of_mem (fun i _ => le_hi xs i), Finset.card_univ, Fintype.card_fin]

lemma hi_mem_image : hi xs ∈ Finset.univ.image xs := by
  obtain ⟨i, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty xs
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩

lemma Bset_ne : (Bset xs).Nonempty :=
  ⟨hi xs, Finset.mem_filter.mpr ⟨hi_mem_image xs, by rw [cle_hi]; omega⟩⟩

lemma Aset_ne : (Aset xs).Nonempty :=
  ⟨hi xs, Finset.mem_filter.mpr ⟨hi_mem_image xs, by rw [cle_hi]; omega⟩⟩

/-- The lower median. -/
noncomputable def ma : ℝ := (Aset xs).min' (Aset_ne xs)
/-- The upper median. -/
noncomputable def mb : ℝ := (Bset xs).min' (Bset_ne xs)

lemma ma_mem : ma xs ∈ Aset xs := Finset.min'_mem _ _
lemma mb_mem : mb xs ∈ Bset xs := Finset.min'_mem _ _

lemma ma_le_mb : ma xs ≤ mb xs := by
  apply Finset.min'_le
  have h := Finset.mem_filter.mp (mb_mem xs)
  exact Finset.mem_filter.mpr ⟨h.1, h.2.le⟩

lemma cle_mono {d e : ℝ} (h : d ≤ e) : cle xs d ≤ cle xs e :=
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith

/-- Below `c`, the data `< c` are the data `≤` the largest of them. -/
lemma exists_data_lt (c : ℝ) (h : 0 < clt xs c) :
    ∃ i, xs i < c ∧ cle xs (xs i) = clt xs c := by
  set S := (Finset.univ.filter fun i => xs i < c) with hS
  have hne : S.Nonempty := Finset.card_pos.mp h
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image S xs hne
  have hjc : xs j < c := (Finset.mem_filter.mp hj).2
  refine ⟨j, hjc, ?_⟩
  unfold cle clt
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi; linarith
  · intro hi
    exact hjmax i (by rw [hS]; simp [hi])

lemma two_clt_ma : 2 * clt xs (ma xs) < n + 1 := by
  by_contra hc
  push Not at hc
  have hpos : 0 < clt xs (ma xs) := by omega
  obtain ⟨i, hi, he⟩ := exists_data_lt xs (ma xs) hpos
  have hmem : xs i ∈ Aset xs :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by omega⟩
  have := Finset.min'_le _ _ hmem
  unfold ma at hi
  linarith

lemma two_clt_mb : 2 * clt xs (mb xs) ≤ n + 1 := by
  by_contra hc
  push Not at hc
  have hpos : 0 < clt xs (mb xs) := by omega
  obtain ⟨i, hi, he⟩ := exists_data_lt xs (mb xs) hpos
  have hmem : xs i ∈ Bset xs :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), by omega⟩
  have := Finset.min'_le _ _ hmem
  unfold mb at hi
  linarith

lemma two_cle_ma : n + 1 ≤ 2 * cle xs (ma xs) := (Finset.mem_filter.mp (ma_mem xs)).2
lemma two_cle_mb : n + 1 < 2 * cle xs (mb xs) := (Finset.mem_filter.mp (mb_mem xs)).2

lemma ma_data : ∃ i, xs i = ma xs := by
  obtain ⟨i, -, h⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (ma_mem xs)).1; exact ⟨i, h⟩
lemma mb_data : ∃ i, xs i = mb xs := by
  obtain ⟨i, -, h⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (mb_mem xs)).1; exact ⟨i, h⟩

/-- `∑ (if P i then 1 else -1) = 2 #P - N`. -/
lemma sum_pm (P : Fin (n + 1) → Prop) [DecidablePred P] :
    (∑ i, if P i then (1 : ℝ) else -1) = 2 * ((Finset.univ.filter P).card : ℝ) - (n + 1) := by
  have : ∀ i, (if P i then (1 : ℝ) else -1) = 2 * (if P i then 1 else 0) - 1 := by
    intro i; split_ifs <;> ring
  simp only [this]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

lemma cost1_right {x y : ℝ} (hxy : x ≤ y) :
    (y - x) * (2 * (cle xs x : ℝ) - (n + 1)) ≤ cost xs 1 y - cost xs 1 x := by
  unfold cost
  simp only [Real.rpow_one]
  rw [← Finset.sum_sub_distrib, cle, ← sum_pm (fun i => xs i ≤ x), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · have h1 := abs_sub_abs_le_abs_sub (x - xs i) (y - xs i)
    have h2 : |x - xs i - (y - xs i)| = y - x := by
      rw [show x - xs i - (y - xs i) = -(y - x) by ring, abs_neg, abs_of_nonneg (by linarith)]
    linarith

lemma cost1_left {x y : ℝ} (hyx : y ≤ x) :
    (x - y) * ((n + 1) - 2 * (clt xs x : ℝ)) ≤ cost xs 1 y - cost xs 1 x := by
  unfold cost
  simp only [Real.rpow_one]
  have e : ((n : ℝ) + 1) - 2 * (clt xs x : ℝ) = -(2 * (clt xs x : ℝ) - (n + 1)) := by ring
  rw [e, clt, ← sum_pm (fun i => xs i < x), ← Finset.sum_sub_distrib, mul_neg, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · have h1 := abs_sub_abs_le_abs_sub (x - xs i) (y - xs i)
    have h2 : |x - xs i - (y - xs i)| = x - y := by
      rw [show x - xs i - (y - xs i) = x - y by ring, abs_of_nonneg (by linarith)]
    linarith
  · push Not at h
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

lemma cost1_convex {a b u : ℝ} (hab : a < b) (hu : u ∈ Set.Icc a b) :
    cost xs 1 u ≤ (b - u) / (b - a) * cost xs 1 a + (u - a) / (b - a) * cost xs 1 b := by
  unfold cost
  simp only [Real.rpow_one]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hba : 0 < b - a := by linarith
  have l1 : 0 ≤ (b - u) / (b - a) := div_nonneg (by linarith [hu.2]) hba.le
  have l2 : 0 ≤ (u - a) / (b - a) := div_nonneg (by linarith [hu.1]) hba.le
  have e : u - xs i = (b - u) / (b - a) * (a - xs i) + (u - a) / (b - a) * (b - xs i) := by
    field_simp; ring
  rw [e]
  calc |(b - u) / (b - a) * (a - xs i) + (u - a) / (b - a) * (b - xs i)|
      ≤ |(b - u) / (b - a) * (a - xs i)| + |(u - a) / (b - a) * (b - xs i)| := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg l1, abs_of_nonneg l2]

lemma cost1_a_eq_b : cost xs 1 (ma xs) = cost xs 1 (mb xs) := by
  have h1 := cost1_right xs (ma_le_mb xs)
  have h2 := cost1_left xs (ma_le_mb xs)
  have c1 : (n : ℝ) + 1 ≤ 2 * (cle xs (ma xs) : ℝ) := by exact_mod_cast two_cle_ma xs
  have c2 : 2 * (clt xs (mb xs) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast two_clt_mb xs
  have := ma_le_mb xs
  nlinarith

lemma minset : {x | Minimizes xs 1 x} = Set.Icc (ma xs) (mb xs) := by
  have hab := ma_le_mb xs
  have hcab := cost1_a_eq_b xs
  have c1 : (n : ℝ) + 1 ≤ 2 * (cle xs (ma xs) : ℝ) := by exact_mod_cast two_cle_ma xs
  have c3 : 2 * (clt xs (ma xs) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast two_clt_ma xs
  have c4 : (n : ℝ) + 1 < 2 * (cle xs (mb xs) : ℝ) := by exact_mod_cast two_cle_mb xs
  -- values inside are the value at `ma`
  have inside : ∀ u ∈ Set.Icc (ma xs) (mb xs), cost xs 1 u = cost xs 1 (ma xs) := by
    intro u hu
    apply le_antisymm
    · rcases eq_or_lt_of_le hab with h | h
      · have : u = ma xs := le_antisymm (h ▸ hu.2) hu.1
        rw [this]
      · have := cost1_convex xs h hu
        rw [← hcab] at this
        have e : (mb xs - u) / (mb xs - ma xs) * cost xs 1 (ma xs) +
            (u - ma xs) / (mb xs - ma xs) * cost xs 1 (ma xs) = cost xs 1 (ma xs) := by
          field_simp; ring
        linarith
    · have := cost1_right xs hu.1
      nlinarith [hu.1]
  have below : ∀ z, z < ma xs → cost xs 1 (ma xs) < cost xs 1 z := by
    intro z hz
    have := cost1_left xs hz.le
    nlinarith
  have above : ∀ z, mb xs < z → cost xs 1 (ma xs) < cost xs 1 z := by
    intro z hz
    have := cost1_right xs hz.le
    rw [← hcab] at this
    nlinarith
  ext u
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hu
    by_contra hn
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · linarith [below u h, hu (ma xs)]
    · linarith [above u h, hu (ma xs)]
  · intro hu z
    rw [inside u hu]
    by_cases h1 : z < ma xs
    · exact (below z h1).le
    by_cases h2 : mb xs < z
    · exact (above z h2).le
    push Not at h1 h2
    rw [inside z ⟨h1, h2⟩]

end median


/-- The sign. -/
noncomputable def sg (t : ℝ) : ℝ := if 0 < t then 1 else if t < 0 then -1 else 0

lemma phi_tendsto_zero (t : ℝ) : Tendsto (fun q => phi q t) (𝓝[>] 0) (𝓝 (sg t)) := by
  rcases lt_trichotomy t 0 with h | h | h
  · have e : sg t = -((-t) ^ (0 : ℝ)) := by
      simp [sg, h, not_lt.mpr h.le]
    rw [e]
    have hc : ContinuousAt (fun q : ℝ => -((-t) ^ q)) 0 :=
      (Real.continuousAt_const_rpow (by linarith)).neg
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr fun q => (phi_negv h).symm
  · subst h
    have e : sg 0 = 0 := by simp [sg]
    rw [e]
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun q hq => (phi_zero hq).symm)
  · have e : sg t = t ^ (0 : ℝ) := by simp [sg, h]
    rw [e]
    have hc : ContinuousAt (fun q : ℝ => t ^ q) 0 := Real.continuousAt_const_rpow h.ne'
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).congr fun q => (phi_pos h).symm

lemma sub_one_tendsto : Tendsto (fun p : ℝ => p - 1) (𝓝[>] 1) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun p hp =>
    Set.mem_Ioi.mpr (sub_pos.mpr (Set.mem_Ioi.mp hp))⟩
  have : Tendsto (fun p : ℝ => p - 1) (𝓝 1) (𝓝 0) := by
    have h := (continuous_sub_right (1 : ℝ)).tendsto 1
    rwa [sub_self] at h
  exact this.mono_left nhdsWithin_le_nhds

section one
variable {n : ℕ} (xs : Fin (n + 1) → ℝ)

lemma G_tendsto_one (x : ℝ) :
    Tendsto (fun p => G xs (p - 1) x) (𝓝[>] 1) (𝓝 (∑ i, sg (x - xs i))) := by
  unfold G
  exact tendsto_finsetSum _ fun i _ => (phi_tendsto_zero (x - xs i)).comp sub_one_tendsto

lemma sg_le_one (t : ℝ) : sg t ≤ 1 := by unfold sg; split_ifs <;> norm_num
lemma neg_one_le_sg (t : ℝ) : -1 ≤ sg t := by unfold sg; split_ifs <;> norm_num

lemma S_pos_above {x : ℝ} (hx : mb xs < x) : 0 < ∑ i, sg (x - xs i) := by
  have h : (∑ i, if xs i ≤ mb xs then (1 : ℝ) else -1) ≤ ∑ i, sg (x - xs i) := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · simp [sg, show 0 < x - xs i by linarith]
    · exact neg_one_le_sg _
  rw [sum_pm] at h
  have c4 : (n : ℝ) + 1 < 2 * (cle xs (mb xs) : ℝ) := by exact_mod_cast two_cle_mb xs
  unfold cle at c4
  linarith

lemma S_neg_below {x : ℝ} (hx : x < ma xs) : ∑ i, sg (x - xs i) < 0 := by
  have h : ∑ i, sg (x - xs i) ≤ ∑ i, if xs i < ma xs then (1 : ℝ) else -1 := by
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · exact sg_le_one _
    · push Not at h
      simp [sg, show x - xs i < 0 by linarith, not_lt.mpr (show x - xs i ≤ 0 by linarith)]
  rw [sum_pm] at h
  have c3 : 2 * (clt xs (ma xs) : ℝ) < (n : ℝ) + 1 := by exact_mod_cast two_clt_ma xs
  unfold clt at c3
  linarith

lemma ev_pos_above {x : ℝ} (hx : mb xs < x) : ∀ᶠ p in 𝓝[>] (1 : ℝ), 0 < G xs (p - 1) x :=
  (G_tendsto_one xs x).eventually (lt_mem_nhds (S_pos_above xs hx))

lemma ev_neg_below {x : ℝ} (hx : x < ma xs) : ∀ᶠ p in 𝓝[>] (1 : ℝ), G xs (p - 1) x < 0 :=
  (G_tendsto_one xs x).eventually (gt_mem_nhds (S_neg_below xs hx))

lemma tendsto_of_brackets (c : ℝ)
    (h : ∀ ε > 0, ∃ u v, c - ε < u ∧ v < c + ε ∧ (∀ᶠ p in 𝓝[>] (1 : ℝ), G xs (p - 1) u < 0) ∧
      (∀ᶠ p in 𝓝[>] (1 : ℝ), 0 < G xs (p - 1) v)) :
    Tendsto (mr xs) (𝓝[>] 1) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h ε hε
  filter_upwards [h1, h2, self_mem_nhdsWithin] with p hp1 hp2 hp3
  have hp3 : 1 < p := hp3
  have hb := root_between xs (sub_pos.mpr hp3) (mr_spec xs hp3).2 hp1 hp2
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith [hb.1, hb.2]

/-- Product of distances to the data on the left. -/
noncomputable def P1 (a x : ℝ) : ℝ := ∏ i ∈ Finset.univ.filter (fun i => xs i ≤ a), (x - xs i)
/-- Product of distances to the data on the right. -/
noncomputable def P2 (b x : ℝ) : ℝ := ∏ i ∈ Finset.univ.filter (fun i => b ≤ xs i), (xs i - x)

lemma no_data_between (i : Fin (n + 1)) : xs i ≤ ma xs ∨ mb xs ≤ xs i := by
  by_contra hc
  push Not at hc
  have hss : (Finset.univ.filter fun j => xs j ≤ ma xs) ⊂
      (Finset.univ.filter fun j => xs j < mb xs) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨i, by simp [hc.2], by simp [hc.1]⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      linarith
  have h1 := Finset.card_lt_card hss
  have h2 := two_clt_mb xs
  have h3 := two_cle_ma xs
  unfold cle clt at *
  omega

lemma S_zero (h : ma xs < mb xs) : (∑ i, if xs i ≤ ma xs then (1 : ℝ) else -1) = 0 := by
  rw [sum_pm]
  have hsub : (Finset.univ.filter fun j => xs j ≤ ma xs) ⊆
      (Finset.univ.filter fun j => xs j < mb xs) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    linarith
  have h1 := Finset.card_le_card hsub
  have h2 := two_clt_mb xs
  have h3 := two_cle_ma xs
  unfold cle clt at *
  have : 2 * (Finset.univ.filter fun j => xs j ≤ ma xs).card = n + 1 := by omega
  have : (2 : ℝ) * ((Finset.univ.filter fun j => xs j ≤ ma xs).card : ℝ) = n + 1 := by
    exact_mod_cast this
  linarith

lemma slope_log {u : ℝ} (hu : 0 < u) :
    Tendsto (fun q : ℝ => q⁻¹ * (u ^ q - 1)) (𝓝[>] 0) (𝓝 (Real.log u)) := by
  have := (Real.hasStrictDerivAt_const_rpow hu 0).hasDerivAt.tendsto_slope_zero_right
  simpa [Real.rpow_zero] using this

lemma filter_right (h : ma xs < mb xs) :
    (Finset.univ.filter fun i => ¬ xs i ≤ ma xs) = Finset.univ.filter fun i => mb xs ≤ xs i := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hi; rcases no_data_between xs i with h' | h'
    · exact absurd h' hi
    · exact h'
  · intro hi; linarith

lemma L_tendsto (h : ma xs < mb xs) {x : ℝ} (hx : x ∈ Set.Ioo (ma xs) (mb xs)) :
    Tendsto (fun p => (p - 1)⁻¹ * G xs (p - 1) x) (𝓝[>] 1)
      (𝓝 (Real.log (P1 xs (ma xs) x) - Real.log (P2 xs (mb xs) x))) := by
  set e : Fin (n + 1) → ℝ := fun i => if xs i ≤ ma xs then 1 else -1 with he
  have hu : ∀ i, 0 < |x - xs i| := by
    intro i
    rcases no_data_between xs i with h' | h'
    · exact abs_pos.mpr (by linarith [hx.1])
    · exact abs_pos.mpr (by linarith [hx.2])
  have hphi : ∀ q : ℝ, ∀ i, phi q (x - xs i) = e i * |x - xs i| ^ q := by
    intro q i
    simp only [he]
    rcases no_data_between xs i with h' | h'
    · rw [if_pos h', phi_pos (by linarith [hx.1]), abs_of_pos (by linarith [hx.1]), one_mul]
    · rw [if_neg (by linarith [hx.2]), phi_negv (by linarith [hx.2]),
        abs_of_neg (by linarith [hx.2])]
      ring
  have hG : ∀ q : ℝ, q⁻¹ * G xs q x = ∑ i, e i * (q⁻¹ * (|x - xs i| ^ q - 1)) := by
    intro q
    have hs := S_zero xs h
    unfold G
    simp only [hphi]
    have : ∑ i, e i * (q⁻¹ * (|x - xs i| ^ q - 1)) =
        q⁻¹ * (∑ i, e i * |x - xs i| ^ q) - q⁻¹ * ∑ i, e i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, he, hs]; ring
  have hlim : Tendsto (fun q => q⁻¹ * G xs q x) (𝓝[>] 0)
      (𝓝 (∑ i, e i * Real.log |x - xs i|)) := by
    simp only [hG]
    exact tendsto_finsetSum _ fun i _ => (slope_log (hu i)).const_mul (e i)
  have hval : ∑ i, e i * Real.log |x - xs i| =
      Real.log (P1 xs (ma xs) x) - Real.log (P2 xs (mb xs) x) := by
    simp only [he]
    rw [show (fun i => (if xs i ≤ ma xs then (1 : ℝ) else -1) * Real.log |x - xs i|) =
        fun i => if xs i ≤ ma xs then Real.log |x - xs i| else -Real.log |x - xs i| by
      funext i; split_ifs <;> ring]
    rw [Finset.sum_ite, filter_right xs h, Finset.sum_neg_distrib, P1, P2,
      Real.log_prod, Real.log_prod]
    · congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        rw [abs_of_pos (by have := (Finset.mem_filter.mp hi).2; linarith [hx.1])]
      · congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [abs_of_neg (by have := (Finset.mem_filter.mp hi).2; linarith [hx.2])]; ring_nf
    · intro i hi; have := (Finset.mem_filter.mp hi).2; linarith [hx.2]
    · intro i hi; have := (Finset.mem_filter.mp hi).2; linarith [hx.1]
  rw [← hval]
  exact hlim.comp sub_one_tendsto

lemma P1_pos {x : ℝ} (hx : ma xs < x) : 0 < P1 xs (ma xs) x :=
  Finset.prod_pos fun i hi => by have := (Finset.mem_filter.mp hi).2; linarith

lemma P2_pos {x : ℝ} (hx : x < mb xs) : 0 < P2 xs (mb xs) x :=
  Finset.prod_pos fun i hi => by have := (Finset.mem_filter.mp hi).2; linarith

lemma ev_pos_L (h : ma xs < mb xs) {x : ℝ} (hx : x ∈ Set.Ioo (ma xs) (mb xs))
    (hP : P2 xs (mb xs) x < P1 xs (ma xs) x) : ∀ᶠ p in 𝓝[>] (1 : ℝ), 0 < G xs (p - 1) x := by
  have hL : 0 < Real.log (P1 xs (ma xs) x) - Real.log (P2 xs (mb xs) x) := by
    have := Real.log_lt_log (P2_pos xs hx.2) hP
    linarith
  filter_upwards [(L_tendsto xs h hx).eventually (lt_mem_nhds hL), self_mem_nhdsWithin]
    with p h1 h2
  have h2 : 0 < p - 1 := sub_pos.mpr h2
  have : G xs (p - 1) x = (p - 1) * ((p - 1)⁻¹ * G xs (p - 1) x) := by field_simp
  rw [this]; exact mul_pos h2 h1

lemma ev_neg_L (h : ma xs < mb xs) {x : ℝ} (hx : x ∈ Set.Ioo (ma xs) (mb xs))
    (hP : P1 xs (ma xs) x < P2 xs (mb xs) x) : ∀ᶠ p in 𝓝[>] (1 : ℝ), G xs (p - 1) x < 0 := by
  have hL : Real.log (P1 xs (ma xs) x) - Real.log (P2 xs (mb xs) x) < 0 := by
    have := Real.log_lt_log (P1_pos xs hx.1) hP
    linarith
  filter_upwards [(L_tendsto xs h hx).eventually (gt_mem_nhds hL), self_mem_nhdsWithin]
    with p h1 h2
  have h2 : 0 < p - 1 := sub_pos.mpr h2
  have : G xs (p - 1) x = (p - 1) * ((p - 1)⁻¹ * G xs (p - 1) x) := by field_simp
  rw [this]; exact mul_neg_of_pos_of_neg h2 h1

lemma P_strictMono {u v : ℝ} (hu : u ∈ Set.Ioo (ma xs) (mb xs))
    (hv : v ∈ Set.Ioo (ma xs) (mb xs)) (huv : u < v) :
    P1 xs (ma xs) u - P2 xs (mb xs) u < P1 xs (ma xs) v - P2 xs (mb xs) v := by
  obtain ⟨ia, hia⟩ := ma_data xs
  obtain ⟨ib, hib⟩ := mb_data xs
  have h1 : P1 xs (ma xs) u < P1 xs (ma xs) v :=
    Finset.prod_lt_prod_of_nonempty
      (fun i hi => by have := (Finset.mem_filter.mp hi).2; linarith [hu.1])
      (fun i _ => by linarith) ⟨ia, by simp [hia]⟩
  have h2 : P2 xs (mb xs) v < P2 xs (mb xs) u :=
    Finset.prod_lt_prod_of_nonempty
      (fun i hi => by have := (Finset.mem_filter.mp hi).2; linarith [hv.2])
      (fun i _ => by linarith) ⟨ib, by simp [hib]⟩
  linarith

lemma exists_c (h : ma xs < mb xs) :
    ∃ c ∈ Set.Ioo (ma xs) (mb xs), P1 xs (ma xs) c = P2 xs (mb xs) c := by
  obtain ⟨ia, hia⟩ := ma_data xs
  obtain ⟨ib, hib⟩ := mb_data xs
  have hcont : ContinuousOn (fun x => P1 xs (ma xs) x - P2 xs (mb xs) x) (Set.Icc (ma xs) (mb xs)) := by
    apply Continuous.continuousOn
    unfold P1 P2
    exact (continuous_finsetProd _ fun i _ => continuous_id.sub continuous_const).sub
      (continuous_finsetProd _ fun i _ => continuous_const.sub continuous_id)
  have ha : P1 xs (ma xs) (ma xs) - P2 xs (mb xs) (ma xs) < 0 := by
    have : P1 xs (ma xs) (ma xs) = 0 :=
      Finset.prod_eq_zero (i := ia) (by simp [hia]) (by rw [hia]; ring)
    rw [this]; linarith [P2_pos xs h]
  have hb : 0 < P1 xs (ma xs) (mb xs) - P2 xs (mb xs) (mb xs) := by
    have : P2 xs (mb xs) (mb xs) = 0 :=
      Finset.prod_eq_zero (i := ib) (by simp [hib]) (by rw [hib]; ring)
    rw [this]; linarith [P1_pos xs h]
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc h.le hcont ⟨ha.le, hb.le⟩
  have hca : c ≠ ma xs := by rintro rfl; simp only at hc0; linarith
  have hcb : c ≠ mb xs := by rintro rfl; simp only at hc0; linarith
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 (Ne.symm hca), lt_of_le_of_ne hc.2 hcb⟩, ?_⟩
  simp only at hc0; linarith

lemma limit_one : ∃ c, Tendsto (mr xs) (𝓝[>] 1) (𝓝 c) ∧ c ∈ Set.Icc (ma xs) (mb xs) ∧
    (ma xs < mb xs → c ∈ Set.Ioo (ma xs) (mb xs) ∧ P1 xs (ma xs) c = P2 xs (mb xs) c ∧
      ∀ c' ∈ Set.Ioo (ma xs) (mb xs), P1 xs (ma xs) c' = P2 xs (mb xs) c' → c' = c) := by
  rcases eq_or_lt_of_le (ma_le_mb xs) with hab | hab
  · refine ⟨ma xs, ?_, ⟨le_rfl, hab.le⟩, fun h => absurd hab h.ne⟩
    apply tendsto_of_brackets
    intro ε hε
    refine ⟨ma xs - ε / 2, ma xs + ε / 2, by linarith, by linarith,
      ev_neg_below xs (by linarith), ev_pos_above xs (by rw [← hab]; linarith)⟩
  · obtain ⟨c, hc, hPc⟩ := exists_c xs hab
    refine ⟨c, ?_, ⟨hc.1.le, hc.2.le⟩, fun _ => ⟨hc, hPc, ?_⟩⟩
    · apply tendsto_of_brackets
      intro ε hε
      set u := max (c - ε / 2) ((ma xs + c) / 2)
      set v := min (c + ε / 2) ((c + mb xs) / 2)
      have hu : u ∈ Set.Ioo (ma xs) (mb xs) :=
        ⟨lt_max_of_lt_right (by linarith [hc.1]), max_lt (by linarith [hc.2]) (by linarith [hc.2])⟩
      have hv : v ∈ Set.Ioo (ma xs) (mb xs) :=
        ⟨lt_min (by linarith [hc.1]) (by linarith [hc.1]), min_lt_of_right_lt (by linarith [hc.2])⟩
      have huc : u < c := max_lt (by linarith) (by linarith [hc.1])
      have hcv : c < v := lt_min (by linarith) (by linarith [hc.2])
      refine ⟨u, v, lt_max_of_lt_left (by linarith), min_lt_of_left_lt (by linarith), ?_, ?_⟩
      · apply ev_neg_L xs hab hu
        have := P_strictMono xs hu hc huc
        linarith
      · apply ev_pos_L xs hab hv
        have := P_strictMono xs hc hv hcv
        linarith
    · intro c' hc' hPc'
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · have := P_strictMono xs hc' hc hl; linarith
      · have := P_strictMono xs hc hc' hl; linarith

end one


end OMA.P_mo_429496_c2

open OMA.P_mo_429496_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_429496_c2.main := by
  intro n xs
  obtain ⟨c, hc, hcI, hcint⟩ := limit_one xs
  refine ⟨⟨ma xs, mb xs, ma_le_mb xs, minset xs⟩, fun y => D_min_iff xs y, ?_,
    ⟨mr xs, fun p hp => mr_min xs hp, mr_two xs, mr_continuousOn xs, mr_tendsto_top xs, c, hc,
      ?_, ?_⟩⟩
  · intro p hp
    exact ⟨mr xs p, mr_min xs hp, fun y hy => min_unique xs hp hy⟩
  · have : c ∈ {x | Minimizes xs 1 x} := by rw [minset xs]; exact hcI
    exact this
  · intro a b hab hset
    rw [minset xs] at hset
    have hab' : ma xs < mb xs := by
      rcases eq_or_lt_of_le (ma_le_mb xs) with h | h
      · exfalso
        have h1 : a ∈ Set.Icc (ma xs) (mb xs) := by rw [hset]; exact ⟨le_rfl, hab.le⟩
        have h2 : b ∈ Set.Icc (ma xs) (mb xs) := by rw [hset]; exact ⟨hab.le, le_rfl⟩
        rw [← h] at h1 h2
        have : a = b := by linarith [h1.1, h1.2, h2.1, h2.2]
        linarith
      · exact h
    obtain ⟨e1, e2⟩ := (Set.Icc_eq_Icc_iff (ma_le_mb xs)).mp hset
    subst e1; subst e2
    exact hcint hab'
