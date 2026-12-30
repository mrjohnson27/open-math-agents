import OMAReductions.R_e_topp16_polygonizations_R1
import Mathlib

-- Credit: @Qwert-ly

section
open Classical
open OMA.S_e_topp16_polygonizations
noncomputable section

local instance (priority := 2000) instDecReachable (V : Type*) (G : SimpleGraph V) :
    DecidableRel G.Reachable := fun _ _ => Classical.propDecidable _
namespace ChordParity

def turn (u v : Point) : ℝ :=
  if (u.2 ≤ 0 ∧ 0 < v.2 ∧ u.1 * v.2 > u.2 * v.1) ∨
     (v.2 ≤ 0 ∧ 0 < u.2 ∧ u.1 * v.2 < u.2 * v.1) then -1 else 1

lemma turn_sq (u v : Point) : turn u v * turn u v = 1 := by
  unfold turn
  split <;> simp

lemma turn_symm (u v : Point) : turn u v = turn v u := by
  unfold turn
  refine if_congr ?_ rfl rfl
  rw [mul_comm v.1 u.2, mul_comm v.2 u.1, or_comm]

-- In a common open half-plane the crossing sign is a product of endpoint signs.
def Lit (a b : ℝ) (u : Point) : Prop := 0 < a * u.1 + b * u.2

def compatible (u v : Point) : Prop := ∃ a b, Lit a b u ∧ Lit a b v

def phase (a : ℝ) (u : Point) : ℝ :=
  if 0 < a ∧ 0 < u.2 then -1 else 1

lemma phase_sq (a : ℝ) (u : Point) : phase a u * phase a u = 1 := by
  unfold phase
  split <;> simp

variable {a b : ℝ} {u v : Point}

lemma cross_up (hu : Lit a b u) (hv : Lit a b v) (yu : u.2 ≤ 0) (yv : 0 < v.2) :
    turn u v = phase a u * phase a v := by
  unfold Lit at hu hv
  have h : 0 < a * (u.1 * v.2 - u.2 * v.1) := by
    linarith only [mul_pos yv hu, mul_nonpos_of_nonpos_of_nonneg yu hv.le]
  rcases mul_pos_iff.mp h with ⟨ha, hd⟩ | ⟨ha, hd⟩
  · have ht := sub_pos.mp hd
    simp [turn, phase, yu, yv, yu.not_gt, ha, ht]
  · have ht := sub_neg.mp hd
    simp [turn, phase, yu, yv, yu.not_gt, ha.not_gt, ht.not_gt]

lemma chart (hu : Lit a b u) (hv : Lit a b v) :
    turn u v = phase a u * phase a v := by
  rcases le_or_gt u.2 0 with yu | yu <;> rcases le_or_gt v.2 0 with yv | yv
  · simp [turn, phase, yu.not_gt, yv.not_gt]
  · exact cross_up hu hv yu yv
  · rw [turn_symm, mul_comm]
    exact cross_up hv hu yv yu
  · by_cases h : 0 < a <;> simp [turn, phase, yu, yv, yu.not_ge, yv.not_ge, h]

lemma throughChart {w : Point} (hu : Lit a b u) (hv : Lit a b v) (hw : Lit a b w) :
    turn u v * turn v w = turn u w := by
  rw [chart hu hv, chart hv hw, chart hu hw, mul_assoc, ← mul_assoc (phase a v),
    phase_sq, one_mul]

lemma split_turn (h : compatible u v) :
    turn u (u + v) * turn (u + v) v = turn u v := by
  obtain ⟨a, b, hu, hv⟩ := h
  refine throughChart hu ?_ hv
  unfold Lit at *
  simp only [Prod.fst_add, Prod.snd_add]
  linarith

-- This second convention distinguishes the two horizontal half-rays.
def side (u : Point) : ℝ :=
  if 0 < u.2 ∨ (u.2 = 0 ∧ u.1 < 0) then -1 else 1

lemma side_sq (u : Point) : side u * side u = 1 := by
  unfold side
  split <;> simp

lemma side_neg (h : u ≠ 0) : side (-u) = -side u := by
  rcases lt_trichotomy u.2 0 with hy | hy | hy
  · simp [side, hy, hy.not_gt, hy.ne]
  · have hx : u.1 ≠ 0 := fun e => h (Prod.ext e hy)
    rcases hx.lt_or_gt with hk | hk
    · simp [side, hy, hk, hk.not_gt]
    · simp [side, hy, hk, hk.not_gt]
  · simp [side, hy, hy.not_gt, hy.ne']

lemma Lit.ne (hu : Lit a b u) : u ≠ 0 := by
  intro e
  simp [Lit, e] at hu

lemma Lit.neg (hu : Lit a b u) : Lit (-a) (-b) (-u) := by
  simpa [Lit] using hu

lemma bright (ha : 0 < a) (hu : Lit a b u) : phase a u = side u := by
  by_cases hy : u.2 = 0
  · have hx : 0 < a * u.1 := by simpa [Lit, hy] using hu
    have hp : 0 < u.1 := pos_of_mul_pos_right hx ha.le
    simp [phase, side, hy, hp.not_gt]
  · simp [phase, side, ha, hy]

lemma vertical (hu : Lit 0 b u) : side u = if 0 < b then -1 else 1 := by
  have h : 0 < b * u.2 := by simpa [Lit] using hu
  rcases mul_pos_iff.mp h with ⟨hb, hy⟩ | ⟨hb, hy⟩
  · simp [side, hb, hy]
  · simp [side, hb.not_gt, hy.not_gt, hy.ne]

lemma antipode (h : compatible u v) :
    turn (-u) (-v) = turn u v * (side u * side v) := by
  obtain ⟨a, b, hu, hv⟩ := h
  rw [chart hu.neg hv.neg, chart hu hv]
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [bright (neg_pos.mpr ha) hu.neg, bright (neg_pos.mpr ha) hv.neg,
      side_neg hu.ne, side_neg hv.ne]
    simp [phase, ha.not_gt]
  · subst a
    rw [vertical hu, vertical hv]
    by_cases hb : 0 < b <;> simp [phase, hb]
  · rw [bright ha hu, bright ha hv, mul_mul_mul_comm, side_sq, side_sq]
    simp [phase, ha.not_gt]

-- Strict separation gives the required charts without a general-position assumption.
lemma compactSeg (x y : Point) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

lemma coords (L : Point →L[ℝ] ℝ) (x : Point) :
    L x = L (1, 0) * x.1 + L (0, 1) * x.2 := by
  have h : x = x.1 • ((1, 0) : Point) + x.2 • ((0, 1) : Point) := by
    ext <;> simp
  calc
    L x = L (x.1 • ((1, 0) : Point) + x.2 • ((0, 1) : Point)) := congrArg L h
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

lemma compat_of_miss (h : (0 : Point) ∉ segment ℝ u v) : compatible u v := by
  obtain ⟨L, t, h0, hs⟩ := geometric_hahn_banach_point_closed
    (convex_segment (𝕜 := ℝ) u v) (compactSeg u v).isClosed h
  rw [map_zero] at h0
  refine ⟨L (1, 0), L (0, 1), ?_, ?_⟩
  · unfold Lit
    rw [← coords]
    exact h0.trans (hs _ (left_mem_segment ℝ u v))
  · unfold Lit
    rw [← coords]
    exact h0.trans (hs _ (right_mem_segment ℝ u v))

lemma corner {x y z : Point} (hxy : x ≠ y) (hyz : y ≠ z)
    (h : Disjoint (openSegment ℝ x y) (segment ℝ y z)) :
    compatible (y - x) (z - y) := by
  apply compat_of_miss
  rintro ⟨s, t, hs, ht, hst, e⟩
  have sp : 0 < s := by
    rcases hs.eq_or_lt with h0 | hp
    · have ht1 : t = 1 := by linarith
      simp only [← h0, ht1, zero_smul, one_smul, zero_add] at e
      exact False.elim (hyz (sub_eq_zero.mp e).symm)
    · exact hp
  have tp : 0 < t := by
    rcases ht.eq_or_lt with h0 | hp
    · have hs1 : s = 1 := by linarith
      simp only [← h0, hs1, zero_smul, one_smul, add_zero] at e
      exact False.elim (hxy (sub_eq_zero.mp e).symm)
    · exact hp
  refine Set.disjoint_left.mp h
    (show s • x + t • y ∈ openSegment ℝ x y from ⟨s, t, sp, tp, hst, rfl⟩) ?_
  refine ⟨s, t, hs, ht, hst, ?_⟩
  rw [smul_sub, smul_sub] at e
  apply sub_eq_zero.mp
  calc
    _ = (s • y - s • x) + (t • z - t • y) := by abel
    _ = 0 := e

lemma square {x y z w : Point} (h : Disjoint (segment ℝ x y) (segment ℝ z w)) :
    turn (z - x) (z - y) * turn (z - y) (w - y) =
    turn (z - x) (w - x) * turn (w - x) (w - y) := by
  obtain ⟨L, s, t, hl, hst, hr⟩ := geometric_hahn_banach_compact_closed
    (convex_segment (𝕜 := ℝ) x y) (compactSeg x y) (convex_segment (𝕜 := ℝ) z w) (compactSeg z w).isClosed h
  have light : ∀ r ∈ segment ℝ x y, ∀ q ∈ segment ℝ z w,
      Lit (L (1, 0)) (L (0, 1)) (q - r) := by
    intro r hr' q hq
    unfold Lit
    rw [← coords, map_sub, sub_pos]
    exact (hl r hr').trans (hst.trans (hr q hq))
  have lx := light x (left_mem_segment ℝ x y)
  have ly := light y (right_mem_segment ℝ x y)
  have hz := left_mem_segment ℝ z w
  have hw := right_mem_segment ℝ z w
  rw [throughChart (lx z hz) (ly z hz) (ly w hw), throughChart (lx z hz) (lx w hw) (ly w hw)]

-- Chords are indexed by the two endpoints along the unrolled cycle.
def d (q : ℕ → Point) (i j : ℕ) := q j - q i
def edge (q : ℕ → Point) (i : ℕ) := d q i (i + 1)
def weight (q : ℕ → Point) (i : ℕ) := turn (edge q i) (edge q (i + 1))
def turns (q : ℕ → Point) (i : ℕ) := ∏ r ∈ Finset.range i, weight q r

-- First follow the diagonal of consecutive edges, then move the second endpoint.
def track (q : ℕ → Point) (i j : ℕ) : ℝ :=
  turns q i * ∏ r ∈ Finset.Ico (i + 1) j, turn (d q i r) (d q i (r + 1))

variable {q : ℕ → Point} {k : ℕ}

lemma diagonal (q : ℕ → Point) (i : ℕ) : track q i (i + 1) = turns q i := by
  simp [track]

lemma track_one (q : ℕ → Point) : track q 0 1 = 1 := by
  rw [diagonal]
  simp [turns]

lemma initial_sq (q : ℕ → Point) (j : ℕ) : track q 0 j * track q 0 j = 1 := by
  simp only [track, turns, Finset.range_zero, Finset.prod_empty, one_mul]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun _ _ => turn_sq _ _

lemma advance (q : ℕ → Point) (i j : ℕ) (h : i + 1 ≤ j) :
    track q i (j + 1) = track q i j * turn (d q i j) (d q i (j + 1)) := by
  unfold track
  rw [Finset.prod_Ico_succ_top h, mul_assoc]

def Clear (q : ℕ → Point) (k : ℕ) : Prop :=
  ∀ i j : ℕ, i + 2 ≤ j → j ≤ k → (0 < i ∨ j < k) →
    Disjoint (segment ℝ (q i) (q (i + 1))) (segment ℝ (q j) (q (j + 1)))

-- Moving the first endpoint gives the same transport, by induction across squares.
lemma shift (hc : Clear q k) (ht : ∀ i, i < k → compatible (edge q i) (edge q (i + 1)))
    (i j : ℕ) (hij : i + 2 ≤ j) (hj : j ≤ k + 1) (hex : 0 < i ∨ j ≤ k) :
    track q (i + 1) j = track q i j * turn (d q i j) (d q (i + 1) j) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have hsum : d q i (i + 2) = edge q i + edge q (i + 1) := by
      unfold edge d
      abel
    rw [diagonal q (i + 1), advance q i (i + 1) le_rfl, diagonal, hsum]
    change turns q (i + 1) = (turns q i * turn (edge q i) (edge q i + edge q (i + 1))) *
      turn (edge q i + edge q (i + 1)) (edge q (i + 1))
    rw [mul_assoc, split_turn (ht i (by omega))]
    exact Finset.prod_range_succ (weight q) i
  | succ j hij ih =>
    have hs :
        turn (d q i j) (d q (i + 1) j) * turn (d q (i + 1) j) (d q (i + 1) (j + 1)) =
        turn (d q i j) (d q i (j + 1)) * turn (d q i (j + 1)) (d q (i + 1) (j + 1)) :=
      square (hc i j hij (by omega) (by omega))
    rw [advance q (i + 1) j hij, advance q i j (by omega), ih (by omega) (by omega),
      mul_assoc, hs, mul_assoc]

lemma neg_compatible (h : compatible u v) : compatible (-u) (-v) := by
  obtain ⟨a, b, hu, hv⟩ := h
  exact ⟨-a, -b, hu.neg, hv.neg⟩

-- The corner omitted from the square array is a triangle at the closing vertex.
lemma wrap (hk : 2 ≤ k) (hq : q (k + 1) = q 0) (hc : Clear q k)
    (ht : ∀ i, i < k → compatible (edge q i) (edge q (i + 1)))
    (hw : compatible (edge q k) (edge q 0)) :
    track q 1 (k + 1) = track q 0 k * turn (-edge q k) (-edge q 0) := by
  have h₁ : d q 0 k = -edge q k := by unfold edge d; rw [hq]; abel
  have h₂ : d q 1 k = -edge q k + -edge q 0 := by unfold edge d; rw [hq]; abel
  have h₃ : d q 1 (k + 1) = -edge q 0 := by unfold edge d; rw [hq]; abel
  rw [advance q 1 k hk, shift hc ht 0 k hk (by omega) (Or.inr le_rfl),
    h₁, h₂, h₃, mul_assoc, split_turn (neg_compatible hw)]

-- Compare the last column with the first row. Their chords are antipodal.
lemma boundary (hk : 2 ≤ k) (hq : q (k + 1) = q 0) (hc : Clear q k)
    (ht : ∀ i, i < k → compatible (edge q i) (edge q (i + 1)))
    (hw : compatible (edge q k) (edge q 0))
    (hr : ∀ i, 1 ≤ i → i < k → compatible (d q 0 i) (d q 0 (i + 1)))
    (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
    track q i (k + 1) = track q 0 i * side (d q 0 i) *
      (track q 0 k * turn (edge q k) (edge q 0) * side (edge q k)) := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [wrap hk hq hc ht hw, antipode hw, track_one, one_mul]
    rw [show d q 0 1 = edge q 0 from rfl]
    ring
  | succ i hi ih =>
    have rev (r : ℕ) : d q r (k + 1) = -d q 0 r := by
      unfold d
      rw [hq]
      abel
    rw [shift hc ht i (k + 1) (by omega) le_rfl (Or.inl hi), ih (by omega),
      advance q 0 i hi, rev i, rev (i + 1), antipode (hr i hi (by omega))]
    have hsq : side (d q 0 i) ^ 2 = 1 := by rw [sq, side_sq]
    ring_nf
    rw [hsq]
    ring

lemma parity (hk : 2 ≤ k) (hq : q (k + 1) = q 0) (hc : Clear q k)
    (ht : ∀ i, i < k → compatible (edge q i) (edge q (i + 1)))
    (hw : compatible (edge q k) (edge q 0))
    (hr : ∀ i, 1 ≤ i → i < k → compatible (d q 0 i) (d q 0 (i + 1)))
    (he : edge q (k + 1) = edge q 0) :
    turns q (k + 1) = -1 := by
  have h := boundary hk hq hc ht hw hr k (by omega) le_rfl
  have rev : d q 0 k = -edge q k := by unfold edge d; rw [hq]; abel
  have hn : edge q k ≠ 0 := by
    obtain ⟨a, b, hu, _⟩ := hw
    exact hu.ne
  rw [diagonal, rev, side_neg hn] at h
  have step : turns q (k + 1) = turns q k * weight q k :=
    Finset.prod_range_succ (weight q) k
  rw [step, h, weight, he]
  calc
    _ = -(track q 0 k * track q 0 k) * (side (edge q k) * side (edge q k)) *
          (turn (edge q k) (edge q 0) * turn (edge q k) (edge q 0)) := by ring
    _ = -1 := by rw [initial_sq, side_sq, turn_sq]; norm_num

lemma translated {x y z : Point} (h : x ∉ segment ℝ y z) :
    compatible (y - x) (z - x) := by
  apply compat_of_miss
  rintro ⟨s, t, hs, ht, hst, e⟩
  rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hst, one_smul, sub_eq_zero] at e
  exact h ⟨s, t, hs, ht, hst, e⟩

variable {n : ℕ} {p : Fin n → Point} {G : SimpleGraph (Fin n)} {f : Fin n → Fin n}

def Plane (p : Fin n → Point) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i j k l, G.Adj i j → G.Adj k l → s(i, j) ≠ s(k, l) →
    Disjoint (openSegment ℝ (p i) (p j)) (segment ℝ (p k) (p l))

lemma avoid (hp : Function.Injective p) (pl : Plane p G)
    {x y z t : Fin n} (hxt : G.Adj x t) (hyz : G.Adj y z)
    (hxy : x ≠ y) (hxz : x ≠ z) : p x ∉ segment ℝ (p y) (p z) := by
  intro h
  have ne : s(y, z) ≠ s(x, t) := by
    intro e
    rcases Sym2.eq_iff.mp e with e | e
    · exact hxy e.1.symm
    · exact hxz e.2.symm
  exact Set.disjoint_left.mp (pl y z x t hyz hxt ne)
    (mem_openSegment_of_ne_left_right (hp.ne hxy.symm) (hp.ne hxz.symm) h)
    (left_mem_segment ℝ _ _)

lemma separated (hp : Function.Injective p) (pl : Plane p G)
    {x y z w : Fin n} (hxy : G.Adj x y) (hzw : G.Adj z w)
    (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) :
    Disjoint (segment ℝ (p x) (p y)) (segment ℝ (p z) (p w)) := by
  have ne : s(x, y) ≠ s(z, w) := by
    intro e
    rcases Sym2.eq_iff.mp e with e | e
    · exact hxz e.1
    · exact hxw e.1
  refine Set.disjoint_left.mpr ?_
  intro r hs ht
  have hx : p x ≠ r := fun e => avoid hp pl hxy hzw hxz hxw (e.symm ▸ ht)
  have hy : p y ≠ r := fun e => avoid hp pl hxy.symm hzw hyz hyw (e.symm ▸ ht)
  exact Set.disjoint_left.mp (pl x y z w hxy hzw ne)
    (mem_openSegment_of_ne_left_right hx hy hs) ht

def Covers (G : SimpleGraph (Fin n)) (f : Fin n → Fin n) : Prop :=
  ∀ i j, G.Adj i j ↔ f i = j ∨ f j = i

lemma forward (cov : Covers G f) (i : Fin n) : G.Adj i (f i) :=
  (cov i _).mpr (Or.inl rfl)

lemma noBack (reg : G.IsRegularOfDegree 2) (hf : Function.Injective f)
    (cov : Covers G f) (i : Fin n) : i ≠ f (f i) := by
  intro h
  have only (j : Fin n) (hj : G.Adj i j) : f i = j := by
    rcases (cov i j).mp hj with e | e
    · exact e
    · exact hf (h.symm.trans e.symm)
  obtain ⟨u, v, hne, pair⟩ := Finset.card_eq_two.mp
    (show (G.neighborFinset i).card = 2 from reg i)
  have hu : G.Adj i u := by rw [← G.mem_neighborFinset, pair]; simp
  have hv : G.Adj i v := by rw [← G.mem_neighborFinset, pair]; simp
  exact hne ((only u hu).symm.trans (only v hv))

lemma localTurn (hp : Function.Injective p) (pl : Plane p G)
    (reg : G.IsRegularOfDegree 2) (hf : Function.Injective f) (cov : Covers G f)
    (i : Fin n) : compatible (p (f i) - p i) (p (f (f i)) - p (f i)) := by
  have h := forward cov i
  have h' := forward cov (f i)
  refine corner (hp.ne h.ne) (hp.ne h'.ne) (pl _ _ _ _ h h' ?_)
  intro e
  rcases Sym2.eq_iff.mp e with e | e
  · exact h.ne e.1
  · exact noBack reg hf cov i e.1

open Function

lemma orbit_mem (cov : Covers G f) (x : Fin n) (i : ℕ) : G.Reachable x (f^[i] x) := by
  induction i with
  | zero => exact SimpleGraph.Reachable.rfl
  | succ i ih =>
    rw [iterate_succ_apply']
    exact ih.trans (forward cov _).reachable

lemma orbit_all (cov : Covers G f) (hf : Injective f) {x y : Fin n} (h : G.Reachable x y) :
    ∃ i : ℕ, f^[i] x = y := by
  have pos := minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ adj ih =>
    obtain ⟨i, hi⟩ := ih
    rcases (cov _ _).mp adj with e | e
    · exact ⟨i + 1, by rw [iterate_succ_apply', hi, e]⟩
    · refine ⟨i + minimalPeriod f x - 1, hf ?_⟩
      have hp : 1 ≤ i + minimalPeriod f x := by omega
      have eq : (i + minimalPeriod f x - 1).succ = i + minimalPeriod f x :=
        Nat.sub_add_cancel hp
      rw [← iterate_succ_apply' f (i + minimalPeriod f x - 1) x, eq,
        iterate_add_minimalPeriod_eq, hi, e]

lemma orbit_prod (cov : Covers G f) (hf : Injective f) (x : Fin n) (w : Fin n → ℝ) :
    (∏ i : Fin n, if G.Reachable x i then w i else 1) =
    ∏ j ∈ Finset.range (minimalPeriod f x), w (f^[j] x) := by
  rw [← Finset.prod_filter]
  symm
  refine Finset.prod_bij (fun i _ => f^[i] x) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, orbit_mem cov x i⟩
  · intro i hi j hj h
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)).mp h
  · intro y hy
    obtain ⟨i, hi⟩ := orbit_all cov hf (Finset.mem_filter.mp hy).2
    have pos := minimalPeriod_pos_of_mem_periodicPts (hf.mem_periodicPts x)
    refine ⟨i % minimalPeriod f x, Finset.mem_range.mpr (Nat.mod_lt i pos), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, hi]

lemma cycleParity (hp : Injective p) (pl : Plane p G)
    (reg : G.IsRegularOfDegree 2) (hf : Injective f) (cov : Covers G f)
    (r : ℕ → Fin n) (hs : ∀ i, r (i + 1) = f (r i))
    (hk : 2 ≤ k) (hc : r (k + 1) = r 0)
    (distinct : ∀ i j, i < j → j ≤ k → r i ≠ r j) :
    turns (fun i => p (r i)) (k + 1) = -1 := by
  let q := fun i => p (r i)
  have adj (i : ℕ) : G.Adj (r i) (r (i + 1)) := by
    rw [hs]
    exact forward cov _
  have hclear : Clear q k := by
    intro i j hij hj hex
    have ne (t : ℕ) (ht : t < j) (ht' : 0 < t ∨ j < k) : r t ≠ r (j + 1) := by
      rcases hj.eq_or_lt with e | e
      · rw [e, hc]
        exact (distinct 0 t (by omega) (by omega)).symm
      · exact distinct t (j + 1) (by omega) (by omega)
    exact separated hp pl (adj i) (adj j) (distinct i j (by omega) hj)
      (ne i (by omega) hex) (distinct (i + 1) j (by omega) hj) (ne (i + 1) (by omega) (by omega))
  have good (i : ℕ) : compatible (edge q i) (edge q (i + 1)) := by
    unfold edge d q
    rw [hs (i + 1), hs i]
    exact localTurn hp pl reg hf cov _
  have he : edge q (k + 1) = edge q 0 := by
    unfold edge d q
    rw [hs (k + 1), hc, hs 0]
  have wrapTurn := good k
  rw [he] at wrapTurn
  refine parity hk (congrArg p hc) hclear (fun i _ => good i) wrapTurn ?_ he
  intro i hi hik
  exact translated (avoid hp pl (adj 0) (adj i)
    (distinct 0 i hi hik.le) (distinct 0 (i + 1) (by omega) hik))

lemma answer : OMA.R_e_topp16_polygonizations_R1.H2 := by
  intro n p hp G _ reg pl f bij cov x
  dsimp only
  let w : Fin n → ℝ := fun i =>
    let u := p (f i) - p i
    let v := p (f (f i)) - p (f i)
    if (u.2 ≤ 0 ∧ 0 < v.2 ∧ u.1 * v.2 > u.2 * v.1) ∨
       (v.2 ≤ 0 ∧ 0 < u.2 ∧ u.1 * v.2 < u.2 * v.1) then (-1 : ℝ) else 1
  change (∏ i : Fin n, if G.Reachable x i then w i else 1) = -1
  rw [orbit_prod cov bij.1 x w]
  let r := fun i : ℕ => f^[i] x
  have hs (i : ℕ) : r (i + 1) = f (r i) := iterate_succ_apply' f i x
  have pos := minimalPeriod_pos_of_mem_periodicPts (bij.1.mem_periodicPts x)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  have hc : r (k + 1) = r 0 := by
    change f^[k.succ] x = x
    rw [← hk, iterate_minimalPeriod]
  have large : 2 ≤ k := by
    by_contra h
    have casesK : k = 0 ∨ k = 1 := by omega
    rcases casesK with e | e
    · rw [e, hs 0] at hc
      exact (forward cov (r 0)).ne hc.symm
    · rw [e, hs 1, hs 0] at hc
      exact noBack reg bij.1 cov (r 0) hc.symm
  have distinct (i j : ℕ) (hij : i < j) (hj : j ≤ k) : r i ≠ r j := by
    have hi' : i < minimalPeriod f x := by omega
    have hj' : j < minimalPeriod f x := by omega
    exact fun h => hij.ne ((iterate_eq_iterate_iff_of_lt_minimalPeriod hi' hj').mp h)
  rw [hk]
  refine Eq.trans ?_ (cycleParity hp pl reg bij.1 cov r hs large hc distinct)
  unfold turns
  refine Finset.prod_congr rfl ?_
  intro i _
  change w (r i) = weight (fun j => p (r j)) i
  unfold weight edge d w turn
  dsimp only
  simp only [hs]

end ChordParity
end
end

theorem OMA.solution : OMA.R_e_topp16_polygonizations_R1.H2 := by
  exact ChordParity.answer
