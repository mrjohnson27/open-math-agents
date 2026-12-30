import OMAReductions.R_Exponentials_four_exponentials_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1

-- Source: https://github.com/openai/math (commit 25d68c071b4859f800ddbe07a3d51f37830104d2, path lean/OAI/NumberTheory/Transcendence, Apache-2.0)
-- Credit: @laurilehtinen (adapted from OpenAI openai/math under Apache License 2.0)
/-!
Adapted under Apache License 2.0 from OpenAI, openai/math
(https://github.com/openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2,
path lean/OAI/NumberTheory/Transcendence, license Apache-2.0).
Shallow <=4-hypothesis reduction / proof file (<= 512 KiB) for site submission via POST /api/submit.
-/

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Scene ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
structure Scene where
  o : Plane
  t : Plane
  w : Plane
  a : Plane
  b : Plane
  r : Plane
  u : Plane
  v : Plane
  p : Plane
namespace Scene
variable (g : Scene)
def wa := perim3 g.o g.a g.t
def wb := perim3 g.o g.b g.t
def wr := perim3 g.o g.r g.t
structure Good (h d : ℝ) : Prop where
  dist_ot_le : dist g.o g.t ≤ 5
  dist_wt : dist g.w g.t = 5
  dist_wa : dist g.w g.a = 3
  dist_wb : dist g.w g.b = 4
  dist_ab : dist g.a g.b = 1
  dist_bt : dist g.b g.t = 1
  dist_at : dist g.a g.t = 2
  spine : dist g.o g.u + dist g.u g.v + dist g.v g.t = dist g.o g.t
  port_a : dist g.a g.u ≤ 10 * h
  port_b : dist g.b g.v ≤ 10 * h
  work : dist g.o g.a + dist g.a g.r + dist g.r g.b + dist g.b g.t
    ≤ dist g.o g.t + 100 * h^2
  split : dist g.o g.r + dist g.r g.b = dist g.o g.b
  gap : g.wr + d * h^2 ≤ g.wb
  detour : dist g.a g.r + dist g.r g.t ≤ 2 + 50 * d^2 * h^2
  op : 1 ≤ dist g.o g.p
  rough : dist g.o g.p + dist g.p g.t = dist g.o g.t
  rough_fee : dist g.w g.o + dist g.o g.p + dist g.p g.a ≤ 3 + 300 * h^2
theorem chord_le_wa : dist g.o g.t ≤ g.wa := by
  unfold wa perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.a g.t]
theorem chord_le_wb : dist g.o g.t ≤ g.wb := by
  unfold wb perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.b g.t]
theorem chord_le_wr : dist g.o g.t ≤ g.wr := by
  unfold wr perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.o g.r g.t]
variable {g} {h d : ℝ}
theorem Good.wb_le_wa (H : g.Good h d) : g.wb ≤ g.wa := by
  unfold wa wb perim3
  linarith only [H.dist_ab, H.dist_at, H.dist_bt, dist_triangle g.o g.a g.b]
theorem Good.wa_le (H : g.Good h d) : g.wa ≤ dist g.o g.t + 50 * h^2 := by
  unfold wa perim3
  rw [dist_comm g.t]
  linarith only [dist_triangle g.a g.r g.b, H.dist_ab, H.dist_bt, H.dist_at, H.work]
theorem Good.rough_fee_b (H : g.Good h d) :
    dist g.w g.o + dist g.o g.p + dist g.p g.b ≤ 4 + 300 * h^2 := by
  linarith only [H.rough_fee, H.dist_ab, dist_triangle g.p g.a g.b]
private def pt (x y : ℝ) : Plane := !₂[x,y]
private def secant (t : ℝ) : ℝ := √(1 + t^2)
private theorem secant_bounds (t : ℝ) :
    1 ≤ secant t ∧ secant t ≤ 1 + t^2 / 2 := by
  unfold secant
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  · linarith only [sq_nonneg t]
  · linarith only [sq_nonneg (t^2)]
private theorem dist_pt {x y u v : ℝ} :
    dist (pt x y) (pt u v) = √((x - u)^2 + (y - v)^2) := by
  simp [pt, EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
private theorem flat {x y z : ℝ} (hz : 0 ≤ z) (hx : y - x = z) :
    dist (pt x 0) (pt y 0) = z := by
  rw [dist_comm, dist_pt, hx, sub_self, zero_pow (by decide), add_zero, Real.sqrt_sq hz]
private theorem slope_dist {x y u v L t : ℝ} (hL : 0 ≤ L)
    (he : (x - u)^2 + (y - v)^2 = L^2 * (1 + t^2)) :
    dist (pt x y) (pt u v) = L * secant t := by
  rw [dist_pt, he, Real.sqrt_mul (sq_nonneg L), Real.sqrt_sq hL]
  rfl
private theorem cap_dist {x y u v L e : ℝ} (hL : 1/2 ≤ L) (he : 0 ≤ e)
    (heq : (x - u)^2 + (y - v)^2 = L^2 + e) :
    dist (pt x y) (pt u v) ≤ L + e := by
  rw [dist_pt, heq]
  exact Real.sqrt_le_iff.mpr ⟨by linarith only [hL, he], by
    linarith only [mul_le_mul_of_nonneg_right hL he, sq_nonneg e]⟩
private theorem port_dist (hh : 0 ≤ h) {x c : ℝ}
    (hc : c^2 ≤ 100) :
    dist (pt x 0) (pt x (c * h)) ≤ 10 * h := by
  rw [dist_pt]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, by
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg h)]⟩
private theorem secant_four (hh2 : h^2 ≤ 1/100) :
    1 + 4 * h^2 ≤ secant (4*h) := by
  apply Real.le_sqrt_of_sq_le
  linarith only [sq_nonneg h, mul_le_mul_of_nonneg_right hh2 (sq_nonneg h)]
set_option maxHeartbeats 800000 in
theorem exists_good (hh : 0 ≤ h) (hh' : h ≤ 1/10)
    (hd : 0 ≤ d) (hd' : d ≤ 1/10) : ∃ g : Scene, g.Good h d := by
  let g : Scene := {
    o := pt 0 (-12*h)
    t := pt 4 0
    w := pt (-1) 0
    a := pt 2 0
    b := pt 3 0
    r := pt (3-d) (-4*d*h)
    u := pt 2 (-6*h)
    v := pt 3 (-3*h)
    p := pt 1 (-9*h)
  }
  have ot : dist g.o g.t = 4 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have ou : dist g.o g.u = 2 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have uv : dist g.u g.v = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have vt : dist g.v g.t = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have op : dist g.o g.p = 1 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have pt' : dist g.p g.t = 3 * secant (3*h) := slope_dist (by norm_num) (by ring)
  have ob : dist g.o g.b = 3 * secant (4*h) := slope_dist (by norm_num) (by ring)
  have orb : dist g.o g.r = (3-d) * secant (4*h) :=
    slope_dist (by linarith only [hd']) (by ring)
  have rb : dist g.r g.b = d * secant (4*h) := slope_dist hd (by ring)
  have oa : dist g.o g.a = 2 * secant (6*h) := slope_dist (by norm_num) (by ring)
  have ar : dist g.a g.r ≤ 1 - d + 16*d^2*h^2 :=
    cap_dist (by linarith only [hd']) (by positivity) (by ring)
  have rt : dist g.r g.t ≤ 1 + d + 16*d^2*h^2 :=
    cap_dist (by linarith only [hd]) (by positivity) (by ring)
  have wo : dist g.w g.o = 1 * secant (12*h) := slope_dist (by norm_num) (by ring)
  have pa : dist g.p g.a = 1 * secant (9*h) := slope_dist (by norm_num) (by ring)
  have bt : dist g.b g.t = 1 := flat (by norm_num) (by ring)
  obtain ⟨h3, h3'⟩ := secant_bounds (3*h)
  have hn := sq_nonneg h
  have hh2 : h^2 ≤ 1/100 := by nlinarith only [hh, hh']
  have dh₁ := mul_nonneg hd hn
  have dh₂ := mul_le_mul_of_nonneg_right hd' hn
  have dh₃ := mul_le_mul_of_nonneg_right hd' dh₁
  refine ⟨g, {
    dist_ot_le := ?_
    dist_wt := flat (by norm_num) (by ring)
    dist_wa := flat (by norm_num) (by ring)
    dist_wb := flat (by norm_num) (by ring)
    dist_ab := flat (by norm_num) (by ring)
    dist_bt := bt
    dist_at := flat (by norm_num) (by ring)
    spine := by rw [ou, uv, vt, ot]; ring
    port_a := port_dist hh (by norm_num)
    port_b := port_dist hh (by norm_num)
    work := ?_
    split := by rw [orb, rb, ob]; ring
    gap := ?_
    detour := ?_
    op := by rw [op, one_mul]; exact h3
    rough := by rw [op, pt', ot]; ring
    rough_fee := ?_
  }⟩
  · linarith only [ot, h3', hh2]
  · rw [oa, rb, ot, bt]
    linarith only [h3, (secant_bounds (6*h)).2, ar,
      mul_le_mul_of_nonneg_left (secant_bounds (4*h)).2 hd, hn, dh₂, dh₃]
  · unfold wr wb perim3
    rw [orb, ob, bt]
    linarith only [mul_le_mul_of_nonneg_left (secant_four hh2) hd, rt, dh₁, dh₃]
  · linarith only [ar, rt, mul_nonneg (sq_nonneg d) hn]
  · rw [wo, op, pa]
    linarith only [(secant_bounds (12*h)).2, h3', (secant_bounds (9*h)).2, hn]
end Scene
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.View ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
variable {X Y Z : Type}
structure View (X : Type) where
  ok : X → Prop
  rel : Plane → X → X → Prop
namespace View
variable {V W U : View X} {s t : Plane}
def original (L : Layout Plane X) : View X := ⟨fun _ => True, L.rel⟩
def Has (V : View X) (s : Plane) (f : X → Y) : Prop :=
  ∀ ⦃x y⦄, V.ok x → V.ok y → V.rel s x y → f x = f y
structure More (W V : View X) : Prop where
  ok ⦃x⦄ : W.ok x → V.ok x
  rel ⦃s x y⦄ : W.rel s x y → V.rel s x y
theorem More.refl (V : View X) : V.More V :=
  ⟨fun _ => id, fun _ _ _ => id⟩
theorem More.trans (w : W.More V) (v : V.More U) : W.More U :=
  ⟨fun _ h => v.ok (w.ok h), fun _ _ _ h => v.rel (w.rel h)⟩
variable {f : X → Y} {g : X → Z}
theorem Has.more (hf : V.Has s f) (w : W.More V) : W.Has s f :=
  fun _ _ hx hy h => hf (w.ok hx) (w.ok hy) (w.rel h)
theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ hx hy h => Prod.ext (hf hx hy h) (hg hx hy h)
theorem Has.map (hf : V.Has s f) (a : Y → Z) : V.Has s (fun x => a (f x)) :=
  fun _ _ hx hy h => congrArg a (hf hx hy h)
theorem Has.fst {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).1) :=
  hf.map _
theorem Has.snd {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).2) :=
  hf.map _
theorem Has.congr (hf : V.Has s f) {g : X → Y} (h : ∀ x, V.ok x → f x = g x) :
    V.Has s g :=
  fun _ _ hx hy e => (h _ hx).symm.trans ((hf hx hy e).trans (h _ hy))
def add (V : View X) (M : Layout Plane Y) : View (X × Y) :=
  ⟨fun z => V.ok z.1, fun s x y => V.rel s x.1 y.1 ∧ M.rel s x.2 y.2⟩
theorem Has.up (hf : V.Has s f) {M : Layout Plane Z} :
    (V.add M).Has s (fun x => f x.1) :=
  fun _ _ hx hy h => hf hx hy h.1
theorem has_of_at (V : View X) {M : Layout Plane Y} {a : Y → Z} (ha : M.At s a) :
    (V.add M).Has s (fun x => a x.2) :=
  fun _ _ _ _ h => ha _ _ h.2
theorem has_snd (V : View X) (s : Plane) (Y : Type) :
    (V.add (Layout.atom s Y)).Has s Prod.snd :=
  fun _ _ _ _ h => h.2 rfl
def assuming (V : View X) (p : X → Prop) : View X :=
  ⟨fun x => V.ok x ∧ p x, V.rel⟩
theorem assuming_more (V : View X) (p : X → Prop) : (V.assuming p).More V :=
  ⟨fun _ h => h.1, fun _ _ _ => id⟩
def plus (V : View X) (M : Layout Plane Y) (f : X → Y) : View X where
  ok := V.ok
  rel s x y := V.rel s x y ∧ M.rel s (f x) (f y)
theorem plus_more (V : View X) (M : Layout Plane Y) (f : X → Y) :
    (V.plus M f).More V :=
  ⟨fun _ => id, fun _ _ _ h => h.1⟩
theorem plus_has (V : View X) (s : Plane) (f : X → Y) :
    (V.plus (Layout.atom s Y) f).Has s f :=
  fun _ _ _ _ h => h.2 rfl
structure Model (V : View X) (L : Layout Plane Y) (G : Y → ℂ) (k : Y → X) : Prop where
  ok ⦃y⦄ : G y ≠ 0 → V.ok (k y)
  rel ⦃s x y⦄ : G x ≠ 0 → G y ≠ 0 → L.rel s x y → V.rel s (k x) (k y)
end View
structure Bill (V : View X) (F : X → ℂ) (p : ℝ) : Prop where
  bound : ∀ ⦃Y⦄ [Finite Y] {L G k} {r : ℝ}, V.Model L G k → TP L G r →
    TP L (fun y : Y => G y * F (k y)) (r + p / Real.log 2)
variable {V W : View X} {F H : X → ℂ} {p q : ℝ}
namespace Bill
theorem mono (h : Bill V F p) (hp : p ≤ q) : Bill V F q := by
  constructor
  intro _ _ _ _ _ _ hk hg
  exact (h.bound hk hg).mono (by gcongr)
theorem congr (h : Bill V F p) (e : ∀ x, V.ok x → F x = H x) : Bill V H p := by
  constructor
  intro _ _ _ G _ _ hk hg
  refine (h.bound hk hg).congr fun y => ?_
  by_cases he : G y = 0
  · rw [he, zero_mul, zero_mul]
  · rw [e _ (hk.ok he)]
theorem pull {U : View Y} (h : Bill V F p) (k : Y → X)
    (ho : ∀ y, U.ok y → V.ok (k y))
    (hr : ∀ s x y, U.ok x → U.ok y → U.rel s x y → V.rel s (k x) (k y)) :
    Bill U (fun y => F (k y)) p := by
  constructor
  intro _ _ _ _ u _ hu hg
  exact h.bound (k := k ∘ u) ⟨fun _ e => ho _ (hu.ok e), fun _ _ _ ex ey e =>
    hr _ _ _ (hu.ok ex) (hu.ok ey) (hu.rel ex ey e)⟩ hg
theorem more (h : Bill V F p) (w : W.More V) : Bill W F p :=
  h.pull id (fun _ h => w.ok h) (fun _ _ _ _ _ h => w.rel h)
theorem constant (V : View X) (a : ℂ) : Bill V (fun _ => a) 0 := by
  constructor
  intro Y _ L _ _ _ _ hg
  rw [zero_div]
  exact hg.mul (TP.const L a)
theorem mul_if (h : Bill V F p) {c : X → Prop} (hc : ∀ x, V.ok x → F x ≠ 0 → c x)
    (h' : Bill (V.assuming c) H q) : Bill V (fun x => F x * H x) (p + q) := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.assuming c).Model L (fun y => G y * F (k y)) k := by
    constructor
    · intro y h
      obtain ⟨hy,hf⟩ := mul_ne_zero_iff.mp h
      exact ⟨hk.ok hy, hc _ (hk.ok hy) hf⟩
    · intro _ _ _ hx hy e
      exact hk.rel (mul_ne_zero_iff.mp hx).1 (mul_ne_zero_iff.mp hy).1 e
  rw [add_div, ← add_assoc]
  exact (h'.bound hm (h.bound hk hg)).congr fun _ => mul_assoc ..
theorem mul (h : Bill V F p) (h' : Bill V H q) : Bill V (fun x => F x * H x) (p + q) :=
  h.mul_if (c := fun _ => True) (by simp) (h'.more (V.assuming_more _))
theorem prod {I : Type*} {s : Finset I} {F : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Bill V (F i) (p i)) :
    Bill V (fun x => ∏ i ∈ s, F i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on <;> simp_all
  · exact constant _ _
  · rename_i ih
    exact h.1.mul ih
theorem sum [Fintype Y] (M : Layout Plane Y) {F : X → Y → ℂ}
    (h : Bill (V.add M) (fun z => F z.1 z.2) p) :
    Bill V (fun x => ∑ y, F x y) p := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.add M).Model (L.prod M) (fun z => G z.1) (fun z => (k z.1, z.2)) :=
    ⟨fun _ h => hk.ok h, fun _ _ _ hx hy e => ⟨hk.rel hx hy e.1, e.2⟩⟩
  exact (h.bound hm (hg.pull (L.local_fst M))).contract.congr
    fun x => (Finset.mul_sum Finset.univ (F (k x)) (G x)).symm
open scoped Classical
theorem tell [Finite Y] (M : Layout Plane Y) (f : X → Y)
    (h : Bill (V.add M) (fun z => if f z.1 = z.2 then 1 else 0) p)
    (h' : Bill (V.plus M f) F q) :
    Bill V F (p + q) := by
  let := Fintype.ofFinite Y
  refine (sum M (F := fun x y => (if f x = y then 1 else 0) * F x) ?_).congr
    (fun x _ => by simp)
  refine h.mul_if (c := fun z => f z.1 = z.2) (by simp) ?_
  refine h'.pull Prod.fst (fun _ h => h.1) ?_
  intro _ x y hx hy e
  refine ⟨e.1, ?_⟩
  rw [hx.2, hy.2]
  exact e.2
variable {L : Layout Plane X}
private theorem extend (L : Layout Plane X) (M : Layout Plane Y) (c : X → Prop) (f : X → Y)
    (hf : ∀ s x y, c x → c y → L.rel s x y → M.rel s (f x) (f y)) :
    ∃ g, L.Local M g ∧ ∀ x, c x → g x = f x := by
  have (s) (a : L.Leg s) : ∃ y, ∀ x, c x → L.coord s x = a → M.rel s y (f x) := by
    by_cases h : ∃ x, c x ∧ L.coord s x = a
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨f x, fun _ hy e => hf s _ _ hx hy ((L.coord_eq_iff ..).mp e.symm)⟩
    · exact ⟨f a.out, fun _ hy e => (h ⟨_, hy, e⟩).elim⟩
  choose r hr using this
  choose g hg using fun x => M.glue (f x) (fun s => r s (L.coord s x))
  refine ⟨g, ?_, ?_⟩
  · intro s x y e
    apply M.trans (hg x s)
    rw [(L.coord_eq_iff ..).mpr e]
    exact M.symm (hg y s)
  · intro x hx
    exact M.separate fun s => M.trans (hg x s) (hr s _ x hx rfl)
theorem of_tp [Finite X] (h : TP L F (p / Real.log 2)) :
    Bill (View.original L) F p := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g,ha,he⟩ := extend M L (fun y => G y ≠ 0) k (fun _ _ _ hx hy e => hk.rel hx hy e)
  refine (hg.mul (h.pull ha)).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]
theorem tp [Finite X] (h : Bill (View.original L) F p) : TP L F (p / Real.log 2) := by
  have hm : (View.original L).Model L (fun _ => 1) id :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ => id⟩
  simpa only [one_mul, id_eq, zero_add] using h.bound hm (TP.const _ _)
theorem of_has {s : Plane} (h : V.Has s F) : Bill V F 0 := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g, ha, he⟩ := extend M (Layout.atom s ℂ) (fun y => G y ≠ 0) (F ∘ k) (by
    rintro _ _ _ hx hy e rfl
    exact h (hk.ok hx) (hk.ok hy) (hk.rel hx hy e))
  rw [zero_div]
  refine (hg.mul ((M.local_atom_iff ..).mp ha).tp).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]; rfl
theorem mul_has (h : Bill V F p) {s : Plane} (g : V.Has s H) :
    Bill V (fun x => F x * H x) p :=
  (h.mul (of_has g)).mono (add_zero _).le
theorem eq [Finite Y] {s t : Plane} {f g : X → Y}
    (hf : V.Has s f) (hg : V.Has t g) :
    Bill V (fun x => if f x = g x then 1 else 0) (dist s t * logCard Y) := by
  have hu : Bill (View.original (Layout.wire s t Y)) (wire Y ℂ) (dist s t * logCard Y) := by
    apply of_tp
    rw [mul_div_assoc]
    exact tp_wire s t Y
  refine hu.pull (fun x => (f x, g x)) (fun _ _ => trivial) ?_
  intro _ _ _ hx hy e
  constructor
  · rintro rfl
    exact hf hx hy e
  · rintro rfl
    exact hg hx hy e
theorem send [Finite Y] {s : Plane} {f : X → Y}
    (hf : V.Has s f) (t : Plane)
    (k : ∀ W : View X, W.More V → W.Has t f → Bill W F p) :
    Bill V F (dist s t * logCard Y + p) :=
  tell (Layout.atom t Y) f (eq hf.up (V.has_snd t Y))
    (k _ (V.plus_more ..) (V.plus_has ..))
theorem kernel [Finite Y] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → Z → ℂ) :
    Bill V (fun x => H (f x) (g x)) (dist s t * logCard Y) := by
  rw [← add_zero (dist s t * _)]
  exact send hf t fun _ w h => of_has ((h.pair (hg.more w)).map fun z => H z.1 z.2)
theorem factor {I : Type} [Fintype I] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → I → ℂ) (K : Z → I → ℂ) :
    Bill V (fun x => ∑ i, H (f x) i * K (g x) i) (dist s t * logCard I) := by
  refine sum (Layout.atom s I) ?_
  rw [← zero_add (dist s t * _)]
  exact (of_has ((hf.up.pair (V.has_snd s I)).map fun z => H z.1 z.2)).mul
    (kernel (V.has_snd s I) hg.up fun i z => K z i)
theorem check {s : Plane} {c : X → Prop} (hc : V.Has s c)
    (k : ∀ W : View X, W.More V → (∀ x, W.ok x → c x) → Bill W F p) :
    Bill V (fun x => (if c x then 1 else 0) * F x) p :=
  ((of_has (hc.map fun b => if b then 1 else 0)).mul_if (by simp)
    (k _ (V.assuming_more c) (fun _ h => h.2))).mono (zero_add _).le
end Bill
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Run ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
open scoped Classical
theorem one_le_log {x : ℝ} (hx : 4 ≤ x) : 1 ≤ Real.log x := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
  apply le_trans _ (Real.log_le_log (by norm_num) hx)
  rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith only [h]
namespace Shape
variable (P : Shape)
abbrev Rail := P.X × P.Y
abbrev Panel :=
  (P.A × P.A × P.A) ×
  (P.B × P.B × P.B) ×
  (P.U × P.U) × (P.Rail × P.Rail)
def layout (g : Scene) : Layout Plane P.Panel :=
  (Layout.triple g.o g.a g.t P.A).prod <|
  (Layout.triple g.o g.b g.t P.B).prod <|
  (Layout.wire g.o g.t P.U).prod (Layout.wire g.w g.t P.Rail)
def goal : P.Panel → ℂ :=
  tmul (triple P.A ℂ) (tmul (triple P.B ℂ) (tmul (wire P.U ℂ) (wire P.Rail ℂ)))
def aim (g : Scene) : ℝ :=
  g.wa * logCard P.A + (g.wb * logCard P.B +
    (dist g.o g.t * logCard P.U + dist g.w g.t * logCard P.Rail))
theorem isTarget (g : Scene) :
    IsTarget (P.layout g) P.goal (P.aim g / Real.log 2) := by
  unfold layout goal aim
  simp only [add_div, mul_div_assoc]
  exact (IsTarget.triple ..).prod <|
    (IsTarget.triple ..).prod ((IsTarget.wire ..).prod (IsTarget.wire ..))
namespace Panel
variable {P} (z : P.Panel)
def o : P.Msg := (z.1.1, z.2.1.1, z.2.2.1.1)
def t : P.Msg := (z.1.2.2, z.2.1.2.2, z.2.2.1.2)
def a : P.A := z.1.2.1
def b : P.B := z.2.1.2.1
def w : P.Rail := z.2.2.2.1
def out : P.Rail := z.2.2.2.2
def Right : Prop :=
  z.o = z.t ∧ z.w.1 = z.out.1 ∧ z.w.2 = z.out.2 ∧
    z.a = z.o.1 ∧ z.b = z.o.2.1
theorem goal_eq : P.goal z = if z.Right then 1 else 0 := by
  simp only [Right, o, t, a, b, w, out, Prod.mk.injEq]
  unfold goal tmul wire triple
  simp [← ite_and, Prod.ext_iff, eq_comm, and_comm, and_left_comm, and_assoc]
def Pass : Prop :=
  P.sendA z.a z.w.1 = P.sendA z.t.1 z.out.1 ∧
    P.sendB z.b z.w.2 = P.sendB z.t.2.1 z.out.2
theorem pass (h : z.Right) : z.Pass := by
  rcases h with ⟨ht,hw₁,hw₂,ha,hb⟩
  rw [Pass, hw₁, hw₂, ha, hb, ht]
  exact ⟨rfl,rfl⟩
def assemble (o t : P.Msg) (a : P.A) (b : P.B) (w out : P.Rail) : P.Panel :=
  ((o.1, a, t.1), (o.2.1, b, t.2.1), (o.2.2, t.2.2), (w, out))
theorem assemble_center : assemble z.o z.t z.a z.b z.w z.out = z := rfl
end Panel
abbrev Frames := P.A ⊕ P.B ⊕ P.Msg × P.Rail
abbrev Frame (K : Type) := P.Frames → K
abbrev Gate (K : Type) := P.Rail → Matrix P.Msg P.Msg K
section
variable {K K' : Type} [CommSemiring K] [CommSemiring K']
def run (f : P.Frame K) (G : P.Gate K) (z : P.Panel) : K :=
  if z.Pass then
    f (.inl z.a) * f (.inr (.inl z.b)) * f (.inr (.inr (z.t,z.out))) *
      G z.w z.t z.o
  else 0
theorem run_map (σ : K →+* K') (f : P.Frame K) (G : P.Gate K) (z : P.Panel) :
    σ (P.run f G z) = P.run (σ ∘ f) (fun w => (G w).map σ) z := by
  by_cases h : z.Pass <;> simp [run,h]
theorem run_add (f : P.Frame K) (G G' : P.Gate K) :
    P.run f (G + G') = P.run f G + P.run f G' := by
  funext z
  by_cases h : z.Pass <;> simp [run,h,mul_add]
end
open Panel
abbrev view (g : Scene) := View.original (P.layout g)
theorem has_o (g : Scene) : (P.view g).Has g.o o :=
  fun _ _ _ _ h => Prod.ext (h.1.1 rfl)
    (Prod.ext (h.2.1.1 rfl) (h.2.2.1.1 rfl))
theorem has_t (g : Scene) : (P.view g).Has g.t t :=
  fun _ _ _ _ h => Prod.ext (h.1.2.2 rfl)
    (Prod.ext (h.2.1.2.2 rfl) (h.2.2.1.2 rfl))
theorem has_w (g : Scene) : (P.view g).Has g.w w :=
  fun _ _ _ _ h => h.2.2.2.1 rfl
theorem has_out (g : Scene) : (P.view g).Has g.t out :=
  fun _ _ _ _ h => h.2.2.2.2 rfl
theorem has_a (g : Scene) : (P.view g).Has g.a a :=
  fun _ _ _ _ h => h.1.2.1 rfl
theorem has_b (g : Scene) : (P.view g).Has g.b b :=
  fun _ _ _ _ h => h.2.1.2.1 rfl
theorem supp_layout (g : Scene) :
    (P.layout g).supp ⊆ {g.o, g.t, g.a, g.b, g.w} := by
  rintro s ⟨x, y, h⟩
  contrapose! h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h
  rcases h with ⟨ho,ht,ha,hb,hw⟩
  simp [layout, Layout.triple, Layout.wire, ho,ht,ha,hb,hw]
def eps (s : ℕ) : ℝ := (s : ℝ) ^ (-30 : ℤ)
def delta (s : ℕ) : ℝ := ((s : ℝ)^3)⁻¹
def h : ℝ := (√P.N)⁻¹
structure Regime (g : Scene) (s n : ℕ) : Prop
    extends P.Valid s n, g.Good P.h (delta s) where
  large : 1000000 ≤ (s : ℝ)
variable {g : Scene} {s n : ℕ}
theorem eps_eq : eps s = ((s : ℝ)^30)⁻¹ := by
  rw [eps, zpow_neg, zpow_ofNat]
theorem eps_nonneg : 0 ≤ eps s := by rw [eps_eq]; positivity
private theorem ten_le_sqrt (h : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    10 ≤ √P.N := by
  have hs' : (1 : ℝ) ≤ s := by linarith
  apply Real.le_sqrt_of_sq_le
  calc
    10 ^ 2 ≤ (s : ℝ)^1 := by linarith
    _ ≤ (s : ℝ)^30 := pow_le_pow_right₀ hs' (by decide)
    _ ≤ P.N := h.size
theorem h_nonneg : 0 ≤ P.h := by unfold h; positivity
theorem valid_h_le (H : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    P.h ≤ 1 / 10 := by
  rw [h, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (P.ten_le_sqrt H hs)
theorem delta_nonneg : 0 ≤ delta s := by unfold delta; positivity
theorem delta_le (hs : 1000000 ≤ (s : ℝ)) : delta s ≤ 1/10 := by
  rw [delta, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  have hs' : (2+1:ℝ) ≤ s := by linarith
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs' _)
theorem exists_regime (H : P.Valid s n) (hs : 1000000 ≤ (s : ℝ)) :
    ∃ g : Scene, P.Regime g s n := by
  obtain ⟨g,hg⟩ := Scene.exists_good P.h_nonneg (P.valid_h_le H hs) delta_nonneg (delta_le hs)
  exact ⟨g, H, hg, hs⟩
theorem logCard_msg : logCard P.Msg = P.N + logCard P.U := by
  rw [logCard_prod, logCard_prod, N, add_assoc]
theorem logCard_panel :
    logCard P.Panel = 2 * logCard P.Msg + P.N + 2 * logCard P.Rail := by
  simp only [Panel, Msg, Rail, logCard_prod, N]
  ring
theorem N_le_msg : P.N ≤ logCard P.Msg := by
  rw [P.logCard_msg]
  exact le_add_of_nonneg_right (logCard_nonneg _)
variable {P} (R : P.Regime g s n)
include R
namespace Regime
theorem one_le : (1 : ℝ) ≤ s := by linarith only [R.large]
theorem pos : 0 < (s : ℝ) := zero_lt_one.trans_le R.one_le
theorem h_le : P.h ≤ 1/10 := P.valid_h_le R.toValid R.large
theorem N_pos : 0 < P.N := (pow_pos R.pos _).trans_le R.size
theorem eps_le : eps s ≤ 1 := by
  rw [eps_eq]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ R.one_le)
theorem h_mul : P.h * √P.N = 1 :=
  inv_mul_cancel₀ (Real.sqrt_pos.mpr R.N_pos).ne'
theorem sq_mul : P.h^2 * P.N = 1 := by
  rw [← Real.sq_sqrt R.N_pos.le, ← mul_pow, R.h_mul, one_pow]
theorem rail_bound : logCard P.Rail ≤ 10 * P.N := by
  rw [logCard_prod]
  exact R.rails
theorem panel_bound : logCard P.Panel ≤ 23 * logCard P.Msg := by
  linarith only [P.logCard_panel, P.N_le_msg, R.rail_bound]
theorem aim_eq : P.aim g =
    5 * logCard P.Rail + dist g.o g.t * logCard P.Msg +
      (g.wa - dist g.o g.t) * logCard P.A + (g.wb - dist g.o g.t) * logCard P.B := by
  rw [aim, R.dist_wt, P.logCard_msg, N]
  ring
theorem le_aim : 5 * logCard P.Rail + dist g.o g.t * logCard P.Msg ≤ P.aim g := by
  rw [R.aim_eq]
  have ha := mul_nonneg (sub_nonneg.mpr g.chord_le_wa) (logCard_nonneg P.A)
  have hb := mul_nonneg (sub_nonneg.mpr g.chord_le_wb) (logCard_nonneg P.B)
  linarith only [ha,hb]
theorem expensive (F : P.Panel → ℂ) :
    Bill (P.view g) F (P.aim g + 2 * P.N) := by
  apply Bill.mono
  · apply Bill.send (P.has_o g) g.t
    intro _ i ho
    apply Bill.send ((P.has_w g).more i) g.t
    intro _ j hw
    apply Bill.send ((P.has_a g).more (j.trans i)) g.t
    intro _ k ha
    apply Bill.send ((P.has_b g).more (k.trans (j.trans i))) g.t
    intro _ l hb
    have LK := l.trans k
    have LKJ := LK.trans j
    have all := LKJ.trans i
    exact Bill.of_has
      (((ho.more LKJ).pair (((P.has_t g).more all).pair
        ((ha.more l).pair (hb.pair ((hw.more LK).pair ((P.has_out g).more all)))))).map
        fun z => F (assemble z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2))
  · rw [R.dist_wt, R.dist_at, R.dist_bt, N]
    linarith only [R.le_aim, logCard_nonneg P.B]
theorem finish {q : ℝ} {U : View P.Panel} (u : U.More (P.view g))
    (hx : U.Has g.a (fun z => z.w.1)) (hy : U.Has g.b (fun z => z.w.2))
    (f : P.Frame ℂ) (G : P.Gate ℂ)
    (hcore : Bill U (fun z => G z.w z.t z.o) q) :
    Bill U (P.run f G) (2 * logCard P.X + logCard P.Y + 3 * eps s + q) := by
  have ha := (P.has_a g).more u
  have hb := (P.has_b g).more u
  have ht := (P.has_t g).more u
  have hw := (P.has_out g).more u
  let sA (z : P.A × P.X) := P.sendA z.1 z.2
  let sB (z : P.B × P.Y) := P.sendB z.1 z.2
  have hA := Bill.eq ((ha.pair hx).map sA) ((ht.fst.pair hw.fst).map sA)
  have hB := Bill.eq ((hb.pair hy).map sB) ((ht.snd.fst.pair hw.snd).map sB)
  have h := ((hA.mul hB).mul_has (ha.map fun a => f (.inl a))).mul_has
    (hb.map fun b => f (.inr (.inl b)))
  refine (((h.mul_has ((ht.pair hw).map fun z => f (.inr (.inr z)))).mul hcore).congr ?_).mono ?_
  · intro z _
    simp [run, Pass, sA, sB, ite_mul, ← ite_and, and_comm]; congr 1
  · rw [R.dist_at, R.dist_bt, eps]
    linarith only [R.returnA, R.returnB]
theorem direct {q : ℝ} (f : P.Frame ℂ) (G : P.Gate ℂ)
    (hcore : ∀ U : View P.Panel, U.Has g.o o → U.Has g.t t →
      U.Has g.a (fun z => z.w.1) → U.Has g.b (fun z => z.w.2) →
      Bill U (fun z => G z.w z.t z.o) q) :
    Bill (P.view g) (P.run f G) (5 * logCard P.Rail + 3 * eps s + q) := by
  apply Bill.mono
  · apply Bill.send (P.has_w g).fst g.a
    intro _ i hx
    apply Bill.send ((P.has_w g).snd.more i) g.b
    intro _ j hy
    exact R.finish (j.trans i) (hx.more j) hy _ _
      (hcore _ ((P.has_o g).more (j.trans i)) ((P.has_t g).more (j.trans i)) (hx.more j) hy)
  · rw [R.dist_wa, R.dist_wb, show logCard P.Rail = _ from logCard_prod _ _]
    exact le_of_eq (by ring)
private theorem rough_factor {I : Type} [Fintype I]
    (f : P.Frame ℂ) (A : P.Rail → Matrix P.Msg I ℂ) (B : P.Rail → Matrix I P.Msg ℂ) :
    Bill (P.view g) (P.run f (fun w => A w * B w))
      (P.aim g + 4000 + dist g.o g.p * (logCard I - logCard P.Msg)) := by
  apply Bill.mono
  · apply Bill.send (P.has_w g) g.o
    intro _ j wo
    apply Bill.send wo g.p
    intro U k wp
    have core : Bill U (fun z => (A z.w * B z.w) z.t z.o)
        (dist g.t g.p * logCard P.Msg + dist g.p g.o * logCard I) := by
      refine Bill.send ((P.has_t g).more (k.trans j)) g.p fun _ i tp => ?_
      exact Bill.factor (tp.pair (wp.more i))
        ((((P.has_o g).more j).pair wo).more (i.trans k))
        (fun z i => A z.2 z.1 i) (fun z i => B z.2 i z.1)
    apply Bill.send wp.fst g.a
    intro _ u hx
    apply Bill.send (wp.snd.more u) g.b
    intro _ v hy
    exact R.finish ((v.trans u).trans (k.trans j)) (hx.more v) hy _ _ (core.more (v.trans u))
  · rw [dist_comm g.t, dist_comm g.p g.o]
    have hc := R.le_aim
    have hr := mul_le_mul_of_nonneg_left R.rail_bound (sq_nonneg P.h)
    rw [← R.rough] at hc
    rw [show logCard P.Rail = _ from logCard_prod _ _] at hc hr ⊢
    linarith only [mul_le_mul_of_nonneg_right R.rough_fee (logCard_nonneg P.X),
      mul_le_mul_of_nonneg_right R.toGood.rough_fee_b (logCard_nonneg P.Y),
      hc, hr, R.sq_mul, R.eps_le]
theorem crude (f : P.Frame ℂ) (G : P.Gate ℂ) :
    Bill (P.view g) (P.run f G) (P.aim g + 4000) := by
  simpa using R.rough_factor f G (fun _ => 1)
theorem rough_drop {I : Type} [Fintype I]
    (tiny : logCard I ≤ logCard P.Msg - 50000 * Real.log s)
    (f : P.Frame ℂ) (A : P.Rail → Matrix P.Msg I ℂ) (B : P.Rail → Matrix I P.Msg ℂ) :
    Bill (P.view g) (P.run f (fun w => A w * B w)) (P.aim g - 10000 * Real.log s) := by
  refine (R.rough_factor f A B).mono ?_
  have hlog : 1 ≤ Real.log s := one_le_log (by linarith only [R.large])
  have ht : logCard I - logCard P.Msg ≤ 0 := by linarith only [hlog, tiny]
  linarith only [mul_le_mul_of_nonpos_right R.op ht, hlog, tiny]
theorem rank_tiny {r : ℝ} (hr : 0 ≤ r)
    (h : r ≤ (s : ℝ)^(-50000 : ℤ) * Nat.card P.Msg) :
    logCard (Fin ⌊r⌋₊) ≤ logCard P.Msg - 50000 * Real.log s := by
  have hs := R.pos
  have hm := Nat.cast_pos (α := ℝ) |>.mpr (Nat.card_pos (α := P.Msg))
  rw [logCard_fin]
  rcases Nat.eq_zero_or_pos ⌊r⌋₊ with h0|hp
  · rw [h0, Nat.cast_zero, Real.log_zero, sub_nonneg]
    calc
      50000 * Real.log s ≤ (s : ℝ) * s := by
        gcongr
        · linarith only [R.large]
        · linarith only [Real.log_le_sub_one_of_pos hs]
      _ = _ ^ 2 := (pow_two _).symm
      _ ≤ (s : ℝ)^30 := pow_le_pow_right₀ R.one_le (by decide)
      _ ≤ _ := R.size.trans P.N_le_msg
  · have k := Real.log_le_log (Nat.cast_pos.mpr hp) ((Nat.floor_le hr).trans h)
    rw [Real.log_mul (by positivity) hm.ne', Real.log_zpow] at k
    push_cast at k
    rw [logCard]
    linarith only [k]
theorem absorb {c : ℝ} (hc : c ≤ 1000000) {a b : ℤ} (e : a < b) :
    c * (s : ℝ)^a ≤ (s : ℝ)^b := by
  calc
    _ ≤ (s : ℝ)^1 * (s : ℝ)^a :=
      mul_le_mul_of_nonneg_right (by simpa using hc.trans R.large) (by positivity)
    _ = (s : ℝ)^(1+a) := by rw [zpow_add₀ R.pos.ne', zpow_one, pow_one]
    _ ≤ _ := zpow_le_zpow_right₀ R.one_le (by omega)
omit R in
private theorem exp_neg_bound {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1) :
    Real.exp (-x) ≤ 1 - x/2 := by
  rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
  exact le_trans (by nlinarith only [hx,h]) (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp x) (by linarith only [h]))
private theorem merge_exp :
    Real.exp (-( (s : ℝ)^(-7 : ℤ) / 100)) +
      Real.exp (-(10000 * Real.log s / 100)) ≤
        Real.exp (-( (s : ℝ)^(-8 : ℤ) / 100)) := by
  have hs := R.pos
  have h0 : (s : ℝ)^(-7 : ℤ) ≤ 1 := (zpow_le_zpow_right₀ R.one_le
    (by decide : (-7:ℤ) ≤ 0)).trans_eq (zpow_zero _)
  have h1 := exp_neg_bound (x := (s : ℝ)^(-7 : ℤ) / 100)
    (by positivity) (by linarith only [h0])
  have h2 : -(10000 * Real.log s / 100) = Real.log ((s : ℝ)^(-100 : ℤ)) := by
    rw [Real.log_zpow]
    push_cast
    ring
  rw [h2, Real.exp_log (by positivity)]
  linarith only [h1, Real.add_one_le_exp (-( (s : ℝ)^(-8 : ℤ) / 100)),
    R.absorb (c := 400) (by norm_num) (by decide : (-100:ℤ) < -7),
    R.absorb (c := 4) (by norm_num) (by decide : (-8:ℤ) < -7)]
omit R in
private theorem pulled (w d : ℝ) :
    (2 : ℝ)^(((w - d) / Real.log 2) / 100) =
      Real.exp (w/100) * Real.exp (-(d/100)) := by
  rw [← Real.exp_add, Real.rpow_def_of_pos (by norm_num)]
  congr 1
  field_simp
  ring
theorem merge (hw : Width (P.layout g).supp 100) {F H : P.Panel → ℂ}
    (hf : Bill (P.view g) F (P.aim g - (s : ℝ)^(-7 : ℤ)))
    (hh : Bill (P.view g) H (P.aim g - 10000 * Real.log s)) :
    Bill (P.view g) (F + H) (P.aim g - (s : ℝ)^(-8 : ℤ)) := by
  let T (b : Bool) := if b then F else H
  let d (b : Bool) := if b then (s : ℝ)^(-7 : ℤ) else 10000 * Real.log s
  have h (b) : TP (P.layout g) (T b) ((P.aim g - d b) / Real.log 2) := by
    cases b
    · exact hh.tp
    · exact hf.tp
  exact Bill.of_tp ((TP.sum_sharp hw (by norm_num) h (by
    rw [Fintype.sum_bool, pulled, pulled, pulled, ← mul_add]
    exact mul_le_mul_of_nonneg_left R.merge_exp (by positivity))).congr (fun _ => by simp [T]))
end Regime
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Slip ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
structure Slip (n : ℕ) where
  t : ℕ
  H : ℕ
  [nz_t : NeZero t]
  [nz_H : NeZero H]
  lo : n ≤ t^2 * H
  hi : t^2 * H ≤ n + H
namespace Slip
noncomputable instance _inst_fa91_nz_t_1 : ∀ {n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Slip n), NeZero.{0} self.t := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Slip.nz_t
noncomputable instance _inst_fa91_nz_H_2 : ∀ {n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Slip n), NeZero.{0} self.H := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Slip.nz_H
abbrev Digit (n : ℕ) := ZMod n × ZMod n
variable {n : ℕ} (s : Slip n)
def L := s.t * s.H
def span := s.L + 3*s.H
instance : NeZero s.L := by unfold L; infer_instance
instance : NeZero s.span := ⟨by
  unfold span
  have := NeZero.ne s.L
  omega⟩
abbrev Coarse := Fin s.t × Fin (s.t^2)
abbrev Front := s.Coarse × Fin s.span
abbrev Last := Fin (s.t^2) × Fin (s.t * s.span)
abbrev Chord := Fin s.H
theorem card_front : Nat.card s.Front = s.t^2 * (s.t * s.span) := by
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.card_fin]
  ring
theorem card_last : Nat.card s.Last = Nat.card s.Front := by
  rw [card_front, Nat.card_prod, Nat.card_fin, Nat.card_fin]
variable [NeZero n]
private def block (x : ZMod n) : Fin s.t :=
  ⟨x.val / s.L, (Nat.div_lt_iff_lt_mul (NeZero.pos s.L)).mpr <| by
    have e : s.t * s.L = s.t^2 * s.H := by unfold L; ring
    exact (x.val_lt.trans_le s.lo).trans_eq e.symm⟩
private def low (x : ZMod n) : Fin s.L :=
  ⟨x.val % s.L, Nat.mod_lt _ (NeZero.pos _)⟩
private theorem block_low (x : ZMod n) :
    (s.L : ZMod n) * (s.block x).val + (s.low x).val = x := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  change ((↑(s.L * (x.val / s.L) + x.val % s.L)) : ZMod n) = x
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
private def key (y : ZMod n) : Fin (s.t^2) :=
  ⟨y.val / s.H, (Nat.div_lt_iff_lt_mul (NeZero.pos s.H)).mpr (y.val_lt.trans_le s.lo)⟩
private def lo₂ (y : ZMod n) : Fin s.H :=
  ⟨y.val % s.H, Nat.mod_lt _ (NeZero.pos _)⟩
private theorem key_lo (y : ZMod n) :
    (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val = y := by
  rw [← Nat.cast_mul, ← Nat.cast_add]
  exact Eq.trans (congrArg _ (Nat.div_add_mod _ _)) (ZMod.natCast_zmod_val _)
private def shift (k : Fin (s.t^2)) (b : ZMod n) : ℕ :=
  (s.lo₂ b).val +
    if s.t^2 ≤ k.val + (s.key b).val then s.t^2 * s.H - n else 0
private theorem shift_lt (k : Fin (s.t^2)) (b : ZMod n) :
    s.shift k b < 2*s.H := by
  have h := s.hi
  unfold shift
  split <;> omega
private theorem shifted (y b : ZMod n) :
    (s.H : ZMod n) * (s.key y + s.key b).val + (s.lo₂ y).val + s.shift (s.key y) b =
      y + b := by
  calc
    _ = (s.H : ZMod n) * (s.key y).val + (s.lo₂ y).val +
        ((s.H : ZMod n) * (s.key b).val + (s.lo₂ b).val) := by
      rw [shift, Fin.val_add_eq_ite]
      split
      · rename_i h
        rw [Nat.cast_sub h, Nat.cast_add, Nat.cast_add, Nat.cast_sub s.lo,
          ZMod.natCast_self, Nat.cast_mul]
        ring
      · rw [Nat.cast_add, Nat.add_zero]
        ring
    _ = _ := by rw [key_lo, key_lo]
variable (x m : Digit n)
private def coarse : s.Coarse :=
  (s.block (x.1 + m.1), s.key x.2 + s.key m.2)
private def i : Fin s.L := s.low (x.1 + m.1)
def v : s.Chord := s.lo₂ x.2
private def b : ℕ := s.shift (s.key x.2) m.2
private def u : ℕ :=
  ((s.L : ZMod n) * (s.coarse x m).1.val - m.1).val
private theorem masked_first :
    (s.L : ZMod n) * (s.coarse x m).1.val + (s.i x m).val = x.1 + m.1 :=
  s.block_low _
private theorem unrotate :
    (s.u x m : ZMod n) + (s.i x m).val = x.1 := by
  rw [u, ZMod.natCast_zmod_val, sub_add_eq_add_sub, masked_first, add_sub_cancel_right]
def oa : s.Front :=
  (s.coarse x m,
    ⟨(s.i x m).val + 3*s.H - ((s.v x).val + s.b x m), by
      exact (Nat.sub_le _ _).trans_lt (Nat.add_lt_add_right (s.i x m).isLt _)⟩)
private theorem oa_eq :
    (s.oa x m).2.val + ((s.v x).val + s.b x m) = (s.i x m).val + 3*s.H := by
  have hb : s.b x m < 2*s.H := s.shift_lt _ _
  have hv : (s.v x).val < s.H := (s.v x).isLt
  exact Nat.sub_add_cancel (by omega)
def ra : s.Front :=
  (s.coarse x m, ⟨(s.i x m).val, (s.i x m).isLt.trans_le (Nat.le_add_right ..)⟩)
def rt : s.Last :=
  (s.key x.2, ⟨s.u x m + (s.i x m).val + (s.v x).val, by
    have hu : s.u x m < n := ZMod.val_lt _
    have hv : (s.v x).val < s.H := (s.v x).isLt
    have hl : s.H ≤ s.L := Nat.le_mul_of_pos_left _ (NeZero.pos _)
    have hr : s.t * s.span = s.t^2 * s.H + 3*s.L := by unfold span L; ring
    have := s.lo
    omega⟩)
def read (p q : s.Front) : Digit n :=
  (s.L * (p.1.1.val : ZMod n) + q.2.val,
   s.H * (p.1.2.val : ZMod n) + (q.2.val + (↑(3*s.H : ℕ) : ZMod n) - p.2.val))
def recover (p : s.Chord) (q : s.Last) : Digit n :=
  ((q.2.val : ZMod n) - p.val, s.H * (q.1.val : ZMod n) + p.val)
theorem read_ok :
    s.read (s.oa x m) (s.ra x m) = x + m := by
  refine Prod.ext (s.masked_first x m) ?_
  change s.H * ((s.key x.2 + s.key m.2).val : ZMod n) +
      ((s.i x m).val + (↑(3*s.H : ℕ) : ZMod n) - (s.oa x m).2.val) = x.2 + m.2
  rw [← Nat.cast_add, ← oa_eq, Nat.cast_add, add_sub_cancel_left, Nat.cast_add,
    ← add_assoc]
  exact s.shifted x.2 m.2
theorem recover_ok : s.recover (s.v x) (s.rt x m) = x := by
  refine Prod.ext ?_ (s.key_lo _)
  change ((↑(s.u x m + (s.i x m).val + (s.v x).val) : ZMod n)) - (s.v x).val = _
  rw [Nat.cast_add, add_sub_cancel_right, Nat.cast_add]
  exact s.unrotate x m
private def atO : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 + 2 * (s.v x).val * s.u x m
private def atR : ℝ :=
  (↑(s.i x m).val : ℝ)^2 + (↑(s.v x).val : ℝ)^2 - 2 * (s.i x m).val * s.b x m
private def atA (p q : s.Front) : ℝ :=
  -2 * ((p.2.val : ℝ) - 3 * s.H) * q.2.val
private def atT (p : s.Chord) (q : s.Last) : ℝ :=
  -2 * p.val * q.2.val
private theorem key_eq {x y m : Digit n}
    (hc : s.coarse x m = s.coarse y m) : s.key x.2 = s.key y.2 :=
  add_right_cancel (congrArg Prod.snd hc)
private def gap (x y m : Digit n) : ℝ :=
  ((s.i x m).val - ((s.i y m).val : ℝ))^2 +
  ((s.v x).val - ((s.v y).val : ℝ))^2
private theorem scores_add (x y m : Digit n) (hc : s.coarse x m = s.coarse y m) :
    s.atO x m + s.atR y m + s.atA (s.oa x m) (s.ra y m) + s.atT (s.v x) (s.rt y m) =
      s.gap x y m := by
  have hb : s.b y m = s.b x m := by unfold b; rw [s.key_eq hc]
  have hu : s.u x m = s.u y m := by unfold u; rw [hc]
  unfold atO atR atA atT gap
  have he := congrArg (Nat.cast (R := ℝ)) (s.oa_eq x m)
  push_cast at he
  rw [hb, hu, eq_sub_of_add_eq he]
  simp only [ra, rt, Nat.cast_add]
  ring
private theorem gap_pos {x y m : Digit n} (hc : s.coarse x m = s.coarse y m)
    (hne : x ≠ y) : 0 < s.gap x y m := by
  unfold gap
  refine lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_
  intro h
  obtain ⟨hi,hv⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp h.symm
  have hi' : (s.i x m).val = (s.i y m).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hi))
  have hv' : (s.lo₂ x.2).val = (s.lo₂ y.2).val :=
    Nat.cast_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp hv))
  apply hne
  apply Prod.ext
  · apply add_right_cancel (b := m.1)
    rw [← s.masked_first x m, ← s.masked_first y m, hc, hi']
  · rw [← s.key_lo x.2, ← s.key_lo y.2, hv', s.key_eq hc]
open Filter Topology
private def monom (t score : ℝ) : ℂ := Real.exp (-t * score)
private theorem monom_add (t a b : ℝ) : monom t (a+b) = monom t a * monom t b := by
  simp [monom, mul_add, Real.exp_add]
def kernelO (t : ℝ) (x m : Digit n) := monom t (s.atO x m)
def kernelR (t : ℝ) (y m : Digit n) := monom t (s.atR y m)
def kernelA (t : ℝ) (a : Digit n) (p q : s.Front) :=
  if p.1 = q.1 ∧ a = s.read p q then monom t (s.atA p q) else 0
def kernelT (t : ℝ) (z : Digit n) (p : s.Chord) (q : s.Last) :=
  if z = s.recover p q then monom t (s.atT p q) else 0
private theorem vanish {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => monom t c) atTop (𝓝 0) := by
  simpa only [monom, neg_mul, Complex.ofReal_zero, Function.comp_def, id_eq] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hc)).ofReal
theorem protocol (x y a z m : Digit n) :
    Tendsto
      (fun t => s.kernelO t x m * s.kernelR t y m *
        s.kernelA t a (s.oa x m) (s.ra y m) *
        s.kernelT t z (s.v x) (s.rt y m))
      atTop (𝓝 (if y = x ∧ a = x + m ∧ z = x then 1 else 0)) := by
  unfold kernelO kernelR kernelA kernelT
  by_cases hy : y = x
  · subst y
    have h : (s.oa x m).1 = (s.ra x m).1 := rfl
    simp only [read_ok, recover_ok, h, true_and]
    by_cases ha : a = x + m
    · by_cases hz : z = x
      · simp only [ha, hz, and_self, ite_true, ← monom_add, s.scores_add _ _ _ rfl]
        simp [gap, monom]
      · simp [hz]
    · simp [ha]
  rw [if_neg (fun h => hy h.1)]
  split_ifs
  · rename_i hc _
    have h : s.coarse x m = s.coarse y m := hc.1
    simp only [← monom_add, s.scores_add _ _ _ h]
    exact vanish (s.gap_pos h (Ne.symm hy))
  all_goals simp
theorem chord_bound (ht : 2 ≤ s.t) :
    logCard s.Chord ≤ Real.log n - 2 * Real.log s.t + 1 / (s.t : ℝ) := by
  have ht' : (2 : ℝ) ≤ s.t := by exact_mod_cast ht
  have htp : (0 : ℝ) < s.t := by linarith
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have hhi : (s.t : ℝ)^2 * s.H ≤ n + (s.H : ℝ) := by exact_mod_cast s.hi
  have hsmall : (s.H : ℝ) * s.t ≤ n := by
    have h : (s.t : ℝ) + 1 ≤ (s.t : ℝ)^2 := by nlinarith only [ht']
    linarith only [mul_le_mul_of_nonneg_right h hH.le, hhi]
  have ht2 := pow_pos htp 2
  have key := Real.log_le_sub_one_of_pos (div_pos (mul_pos ht2 hH) hn)
  rw [Real.log_div (mul_pos ht2 hH).ne' hn.ne', Real.log_mul ht2.ne' hH.ne',
    Real.log_pow] at key
  have h' : (s.t : ℝ)^2 * s.H / n - 1 ≤ 1 / s.t := by
    rw [div_sub_one hn.ne', div_le_div_iff₀ hn htp]
    linarith only [mul_le_mul_of_nonneg_right hhi htp.le, hsmall]
  rw [logCard_fin]
  push_cast at key
  linarith only [key, h']
theorem front_bound (ht : 2 ≤ s.t) :
    logCard s.Front ≤ Real.log n + 2 * Real.log s.t + 4 / (s.t : ℝ) := by
  have htp : (0 : ℝ) < s.t := Nat.cast_pos.mpr (NeZero.pos _)
  have hH : (0 : ℝ) < s.H := Nat.cast_pos.mpr (NeZero.pos _)
  have h : 0 < (s.t : ℝ) + 3 := by positivity
  have key := Real.log_le_sub_one_of_pos (div_pos h htp)
  rw [Real.log_div h.ne' htp.ne', div_sub_one htp.ne', add_sub_cancel_left] at key
  have chord := s.chord_bound ht
  rw [logCard_fin] at chord
  have eq : (Nat.card s.Front : ℝ) = (s.t : ℝ)^3 * (s.t + 3) * s.H := by
    rw [card_front, span, L]
    push_cast
    ring
  rw [logCard, eq, Real.log_mul (by positivity) hH.ne',
    Real.log_mul (by positivity) h.ne', Real.log_pow]
  push_cast
  linarith only [key, chord, show (1 : ℝ)/s.t + 3/s.t = 4/s.t by ring]
omit [NeZero n] in
theorem logCard_last : logCard s.Last = logCard s.Front := by
  rw [logCard, card_last, logCard]
theorem exists_slip (N : ℝ) (hN : 2 ≤ N)
    (big : 8 * Real.log N ≤ Real.log n) :
    ∃ s : Slip n, 2 ≤ s.t ∧ N ≤ s.t ∧ Real.log s.t ≤ 2 * Real.log N := by
  have hp : 0 < N := by linarith
  let t := ⌈N⌉₊
  have hNt : N ≤ t := Nat.le_ceil _
  have ht : (0 : ℝ) < t := hp.trans_le hNt
  have hlog := Real.log_le_log ht (show (t : ℝ) ≤ N^2 by
    exact (Nat.ceil_lt_add_one hp.le).le.trans (by nlinarith only [hN]))
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos _)
  have tle : (t : ℝ)^4 ≤ n := by
    rw [← Real.log_le_log_iff (pow_pos ht _) hn, Real.log_pow]
    push_cast
    linarith only [big, hlog]
  have tle' : t^2 * t^2 ≤ n := by
    rw [← pow_add]
    exact_mod_cast tle
  have ht' : 0 < t := by exact_mod_cast ht
  let s : Slip n := {
    t
    H := n / (t^2) + 1
    nz_t := ⟨ht'.ne'⟩
    lo := (Nat.lt_mul_div_succ n (pow_pos ht' 2)).le
    hi := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_div_le ..)
        (Nat.le.step ((Nat.le_div_iff_mul_le (pow_pos ht' 2)).mpr tle'))
  }
  exact ⟨s, show 2 ≤ t by exact_mod_cast hN.trans hNt, hNt, hlog⟩
end Slip
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Channel ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Tensor
open scoped Classical
variable {X : Type} {V : View X} {F : X → ℂ} {p : ℝ}
namespace Bill
open Filter Topology in
theorem limit {G : ℝ → X → ℂ} (ht : ∀ x, Tendsto (fun t => G t x) atTop (𝓝 (F x)))
    (h : ∀ t, Bill V (G t) p) : Bill V F p := by
  constructor
  intro Y _ L H k r hk hr
  exact (isClosed_tp L _).mem_of_tendsto
    (f := fun t y => H y * G t (k y)) (b := atTop)
    (tendsto_pi_nhds.mpr fun y => tendsto_const_nhds.mul (ht (k y)))
    (Eventually.of_forall fun t => (h t).bound hk hr)
theorem broadcast {T : Set Plane} (hT : T.Finite) {w : ℝ} (hw : Width T w)
    {Y : Type} [Finite Y] {f : X → Y}
    {s : Plane} (hf : V.Has s f) (hs : s ∈ T)
    (k : ∀ W : View X, W.More V → (∀ t ∈ T, W.Has t f) → Bill W F p) :
    Bill V F (w * logCard Y + p) := by
  let := hT.fintype
  let site : Option T → Plane := fun o => Option.elim o s Subtype.val
  let tuple (z : X × (T → Y)) : Option T → Y := fun o => Option.elim o (f z.1) z.2
  refine tell (Layout.shared Subtype.val Y) (fun x (_ : T) => f x) ?_
    (k _ (V.plus_more ..) (fun t h _ _ _ _ e => e.2 ⟨t, h⟩ rfl))
  have hb : Bill (View.original (Layout.shared site Y)) (shared _ _ _) (w * logCard Y) := by
    apply of_tp
    rw [mul_div_assoc]
    exact hw.tp site (by rintro (_|t); exact hs; exact t.2) Y
  refine (hb.pull tuple (fun _ _ => trivial) ?_).congr ?_
  · rintro _ x y hx hy e (_|t) rfl
    · exact hf hx hy e.1
    · exact e.2 t rfl
  · intro z _
    simp [shared, tuple, Option.forall, funext_iff]
    grind
end Bill
theorem Bill.duo {A B C : Type} [Finite A] [Finite B]
    {s t u : Plane} {x : X → A} {y : X → B} {z : X → C}
    (hx : V.Has s x) (hy : V.Has t y) (hz : V.Has u z)
    (K : C → A → B → ℂ) :
    Bill V (fun q => K (z q) (x q) (y q))
      (dist s u * logCard A + dist t u * logCard B) := by
  exact send hx u fun _ i hx' =>
    kernel (hy.more i) ((hz.more i).pair hx') (fun y zx => K zx.1 zx.2 y)
variable {n : ℕ}
namespace Slip
variable [NeZero n]
private def fee (u : Slip n) (o a r t : Plane) :=
  (dist o a + dist a r + dist r t) * logCard u.Front + dist o t * logCard u.Chord
variable {o a r t : Plane}
private theorem single (u : Slip n) {x y w z m : X → Digit n}
    (hx : V.Has o x) (hy : V.Has r y) (hw : V.Has a w) (hz : V.Has t z)
    (hmo : V.Has o m) (hmr : V.Has r m) :
    Bill V (fun q => if y q = x q ∧ w q = x q + m q ∧ z q = x q then 1 else 0)
      (fee u o a r t) := by
  refine Bill.limit (fun q => u.protocol ..) ?_
  intro b
  have ho := hx.pair hmo
  have hr := hy.pair hmr
  have hb := (Bill.of_has (ho.map (Function.uncurry (u.kernelO b)))).mul_has
    (hr.map (Function.uncurry (u.kernelR b)))
  have h₁ := Bill.duo (ho.map (Function.uncurry u.oa)) (hr.map (Function.uncurry u.ra))
    hw (u.kernelA b)
  have h₂ := Bill.duo (hx.map u.v) (hr.map (Function.uncurry u.rt)) hz (u.kernelT b)
  refine ((hb.mul h₁).mul h₂).mono ?_
  rw [fee, dist_comm r a, u.logCard_last]
  exact le_of_eq (by ring)
variable {e : ℕ}
private theorem stack (u : Slip n) {x y w z m : X → Digs n e}
    (hx : V.Has o x) (hy : V.Has r y) (hw : V.Has a w) (hz : V.Has t z)
    (hmo : V.Has o m) (hmr : V.Has r m) :
    Bill V (fun q => if y q = x q ∧ w q = x q + m q ∧ z q = x q then 1 else 0)
      (e * fee u o a r t) := by
  let c (i : Fin e) (d : Digs n e) := d i
  refine ((Bill.prod (s := Finset.univ) fun i _ =>
    u.single (hx.map (c i)) (hy.map (c i)) (hw.map (c i)) (hz.map (c i))
      (hmo.map (c i)) (hmr.map (c i))).mono (by simp)).congr ?_
  intro q _
  rw [Finset.prod_boole]
  simp [funext_iff, c, forall_and]
private theorem relay (u : Slip n) {x m : X → Digs n e}
    (hx : V.Has o x) (hmo : V.Has o m) (hmr : V.Has r m)
    (k : ∀ W : View X, W.More V → W.Has a (fun q => x q + m q) →
      W.Has r x → W.Has t x → Bill W F p) :
    Bill V F (e * fee u o a r t + p) := by
  let T := Layout.triple r a t (Digs n e)
  refine Bill.tell T (fun q => (x q, x q + m q, x q)) ?_
    (k _ (V.plus_more ..) (fun _ _ _ _ h => h.2.2.1 rfl)
      (fun _ _ _ _ h => h.2.1 rfl) (fun _ _ _ _ h => h.2.2.2 rfl))
  have hy : (V.add T).Has r (fun q => q.2.1) := fun _ _ _ _ h => h.2.1 rfl
  have hw : (V.add T).Has a (fun q => q.2.2.1) := fun _ _ _ _ h => h.2.2.1 rfl
  have hz : (V.add T).Has t (fun q => q.2.2.2) := fun _ _ _ _ h => h.2.2.2 rfl
  refine (u.stack hx.up hy hw hz hmo.up hmr.up).congr ?_
  rintro ⟨q, y, w, z⟩ _
  simp [eq_comm]
end Slip
namespace Shape
def τ (s : ℕ) : ℝ := (s : ℝ)^(-6 : ℤ)
def rate (P : Shape) (g : Scene) (s : ℕ) := g.wa + 1000 * τ s * P.h^2
variable {P : Shape} {g : Scene} {s : ℕ} (R : P.Regime g s n)
theorem τ_nonneg : 0 ≤ τ s := by unfold τ; positivity
theorem τ_eq_sq : τ s = (delta s)^2 := by
  rw [τ, zpow_neg, zpow_ofNat, delta, inv_pow, ← pow_mul]
include R
namespace Regime
theorem eps_le_τ : eps s ≤ τ s :=
  zpow_le_zpow_right₀ R.one_le (by decide)
theorem τ_le : τ s ≤ 1 :=
  (zpow_le_zpow_right₀ R.one_le (by decide : (-6:ℤ) ≤ 0)).trans_eq (zpow_zero _)
omit R in
private theorem route_est {d c w h τ L T v front chord : ℝ}
    (hd₀ : 0 ≤ d) (hc₀ : 0 ≤ c) (hh₀ : 0 ≤ h) (hL : 0 ≤ L) (hT₀ : 0 ≤ T) (hv₀ : 0 ≤ v)
    (hh : h ≤ 1/100) (hτ : τ ≤ 1) (hc : c ≤ 5) (hw : w ≤ c + 50 * h)
    (hd : d + c ≤ 2 * w + 50 * τ * h)
    (wide : 1 ≤ τ * L) (hT : T ≤ 2 * τ * L) (hv : v ≤ h)
    (hf : front ≤ L + 2 * T + 4 * v)
    (hg : chord ≤ L - 2 * T + v) :
    d * front + c * chord ≤ (w + 1000 * τ * h) * (2 * L) := by
  have gd : d - c ≤ 150 * h := by
    linarith only [hd, hw, mul_le_mul_of_nonneg_right hτ hh₀]
  have gd' : 4 * d + c ≤ 60 := by linarith only [gd, hc, hh]
  have gT := mul_le_mul gd hT hT₀ (by positivity)
  have gv := mul_le_mul gd' hv hv₀ (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hf hd₀, mul_le_mul_of_nonneg_left hg hc₀,
    mul_le_mul_of_nonneg_right hd hL, gT, gv, hh₀, mul_le_mul_of_nonneg_right wide hh₀]
variable [NeZero n]
private theorem slip {r : Plane} (hr : r = g.b ∨ r = g.r) :
    ∃ u : Slip n, u.fee g.o g.a r g.t ≤ P.rate g s * (2 * Real.log n) := by
  have hs : (8:ℝ) ≤ (s : ℝ)^30 := by
    exact le_trans (by linarith only [R.large])
      (pow_le_pow_right₀ R.one_le (by decide : 1 ≤ 30))
  have hN : (8:ℝ) ≤ P.N := hs.trans R.size
  have hone : 1 ≤ Real.log P.N := one_le_log (by linarith only [hN])
  have hL := Real.log_natCast_nonneg n
  have big : 8 * Real.log P.N ≤ Real.log n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hone)).trans
      ((le_div_iff₀ (pow_pos R.pos _)).mp R.digits)
  obtain ⟨u, hu, ht, hT⟩ := Slip.exists_slip P.N (by linarith only [hN]) big
  have hw : Real.log P.N ≤ τ s * Real.log n :=
    le_trans (by rw [eps_eq, ← div_eq_inv_mul]; exact R.digits)
      (mul_le_mul_of_nonneg_right R.eps_le_τ hL)
  refine ⟨u, route_est (v := 1 / u.t) (by positivity) dist_nonneg (sq_nonneg _) hL
    (Real.log_natCast_nonneg u.t) (by positivity) ?_
    R.τ_le R.dist_ot_le R.toGood.wa_le ?_
    (hone.trans hw) (by linarith only [hT, hw]) ?_ ?_ (u.chord_bound hu)⟩
  · nlinarith only [R.h_le, P.h_nonneg]
  · rw [Scene.wa, perim3, dist_comm g.t g.o, R.dist_at, τ_eq_sq]
    rcases hr with rfl|rfl
    · linarith only [R.dist_ab, R.dist_bt, mul_nonneg (sq_nonneg (delta s)) (sq_nonneg P.h)]
    · linarith only [R.detour]
  · rw [h, inv_pow, Real.sq_sqrt R.N_pos.le, ← one_div]
    exact one_div_le_one_div_of_le R.N_pos ht
  · rw [← mul_div_assoc, mul_one]
    exact u.front_bound hu
theorem relay {r : Plane} (hr : r = g.b ∨ r = g.r)
    {e : ℕ} {x m : X → Digs n e}
    (hx : V.Has g.o x) (hmo : V.Has g.o m) (hmr : V.Has r m)
    (k : ∀ W : View X, W.More V → W.Has g.a (fun q => x q + m q) →
      W.Has r x → W.Has g.t x → Bill W F p) :
    Bill V F (P.rate g s * logCard (Digs n e) + p) := by
  obtain ⟨u, h⟩ := R.slip hr
  refine (u.relay hx hmo hmr k).mono ?_
  rw [logCard_digs, mul_left_comm]
  gcongr
end Regime
end Shape
variable {I K : Type}
def Mask.follow (L : Mask n I K) := logCard (Digs n L.e) + logCard (Digs n L.f)
namespace Shape
def channel (P : Shape) (g : Scene) (s : ℕ) (L : Mask n I K) :=
  g.wb * logCard L.C + g.wr * logCard L.D + P.rate g s * L.follow
variable {P : Shape} {g : Scene} {s : ℕ} (R : P.Regime g s n)
include R
namespace Regime
theorem width : Width (P.layout g).supp 100 := by
  refine ((width_polygon (n := 4) ![g.o, g.t, g.a, g.b, g.w]).subset
    ((P.supp_layout g).trans ?_)).mono ?_
  · simp [Set.insert_subset_iff]
  · simp [semiPerim, Fin.sum_univ_succ]
    rw [dist_comm g.t g.a, dist_comm g.b g.w]
    linarith only [R.dist_ab, R.dist_at, R.dist_wb, R.dist_wt, R.dist_ot_le,
      dist_triangle g.w g.t g.o, dist_comm g.o g.t]
theorem quad : Width {g.o, g.r, g.b, g.t} g.wb := by
  have h := width_quad g.o g.r g.b g.t
  rw [R.split] at h
  exact h
theorem transmit [NeZero n] (L : Mask n I K) {i : X → I} {j : X → K}
    (hi : V.Has g.o i) (ho : V.Has g.o j) (hr : V.Has g.r j) (hb : V.Has g.b j)
    (k : ∀ W : View X, W.More V → W.Has g.a (fun q => L.front (j q) (i q)) →
      W.Has g.b (fun q => L.back (i q)) → W.Has g.t i → Bill W F p) :
    Bill V F (P.channel g s L + p) := by
  rw [channel, Mask.follow, mul_add]
  simp only [add_assoc]
  refine Bill.broadcast (by simp) R.quad (hi.map L.c) (by simp) fun _ u hc => ?_
  refine Bill.broadcast (by simp) (width_triangle g.o g.r g.t)
    ((hi.more u).map L.d) (by simp) fun _ v hd => ?_
  have vu := v.trans u
  have cb := (hc g.b (by simp)).more v
  let μ := Function.uncurry L.μ
  refine R.relay (.inl rfl) ((hi.more vu).map L.E)
    (((ho.pair (hi.map L.c)).more vu).map μ)
    (((hb.more vu).pair cb).map μ)
    fun _ w ae be te => ?_
  let ν (z : K × L.C × L.D) := L.ν z.1 z.2.1 z.2.2
  have rr := ((hc g.r (by simp)).more v).pair (hd g.r (by simp))
  refine R.relay (.inr rfl) ((hi.more (w.trans vu)).map L.F)
    (((ho.pair ((hi.map L.c).pair (hi.map L.d))).map ν).more (w.trans vu))
    ((((hr.more vu).pair rr).map ν).more w)
    fun _ z af _ tf => ?_
  have zw := z.trans w
  refine k _ (zw.trans vu) ((ae.more z).pair af) ((cb.more zw).pair (be.more z)) ?_
  have ct := (hc g.t (by simp)).more (zw.trans v)
  have dt := (hd g.t (by simp)).more zw
  exact fun _ _ hx hy e => L.inj (ct.pair (dt.pair ((te.more z).pair tf)) hx hy e)
variable {L : Mask n I K} (H : L.Valid s (logCard P.A) P.N)
include H
private theorem gain :
    (s : ℝ)^(-5 : ℤ) ≤ (g.wb - g.wr) * logCard L.D := by
  calc
    _ = delta s / (s : ℝ)^2 := by
      rw [delta, zpow_neg, zpow_ofNat, show 5 = (3:ℕ)+2 from rfl, pow_add, mul_inv,
        div_eq_mul_inv]
    _ = (delta s * P.h^2) * (P.N / (s : ℝ)^2) := by
      rw [← mul_div_assoc, mul_assoc, R.sq_mul, mul_one]
    _ ≤ (delta s * P.h^2) * logCard L.D :=
      mul_le_mul_of_nonneg_left H.saving (mul_nonneg delta_nonneg (sq_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [R.gap]) (logCard_nonneg _)
omit R in
private theorem follow_le : L.follow ≤ logCard P.A + P.N * eps s := by
  rw [eps_eq, ← div_eq_mul_inv]
  exact H.budget
private theorem detour_loss :
    1000 * τ s * P.h^2 * L.follow ≤ 2000 * τ s := by
  have a : logCard P.A ≤ P.N := le_add_of_nonneg_right (logCard_nonneg _)
  have hf : L.follow ≤ 2 * P.N := by
    linarith only [a, follow_le H, mul_le_mul_of_nonneg_left R.eps_le R.N_pos.le]
  have ht : 0 ≤ τ s := τ_nonneg
  calc
    _ ≤ 1000 * τ s * P.h^2 * (2 * P.N) := mul_le_mul_of_nonneg_left hf (by positivity)
    _ = 2000 * τ s * (P.h^2 * P.N) := by ring
    _ = _ := by rw [R.sq_mul, mul_one]
omit H in
private theorem overhead {c x : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 50 * P.h^2)
    (hx : x ≤ P.N * eps s) : c * x ≤ 50 * eps s := by
  calc
    _ ≤ c * (P.N * eps s) := mul_le_mul_of_nonneg_left hx hc
    _ ≤ (50 * P.h^2) * (P.N * eps s) :=
      mul_le_mul_of_nonneg_right hc' (mul_nonneg R.N_pos.le eps_nonneg)
    _ = _ := by rw [mul_assoc, ← mul_assoc (P.h^2), R.sq_mul, one_mul]
omit H in
theorem wb_le : g.wb ≤ 10 := by
  have h : P.h^2 ≤ 1/100 := by nlinarith only [P.h_nonneg, R.h_le]
  linarith only [R.toGood.wb_le_wa, R.toGood.wa_le, R.dist_ot_le, h]
theorem channel_bound (hi : logCard I ≤ P.N * (1 + eps s)) :
    P.channel g s L ≤ dist g.o g.t * logCard I +
      (g.wa - g.wb) * logCard P.A + (g.wb - dist g.o g.t) * P.N +
      110 * eps s + 2000 * τ s - (s : ℝ)^(-5 : ℤ) := by
  have hpad : logCard L.C + logCard L.D + L.follow ≤ logCard I + eps s := by
    rw [Mask.follow, ← add_assoc]
    exact H.padding
  have hc := g.chord_le_wb
  have hw : 0 ≤ g.wb := dist_nonneg.trans hc
  have h₁ : (g.wa - g.wb) * (L.follow - logCard P.A) ≤ 50 * eps s :=
    R.overhead (sub_nonneg.mpr R.toGood.wb_le_wa) (by linarith only [R.toGood.wa_le, hc])
      (by linarith only [follow_le H])
  have h₂ : (g.wb - dist g.o g.t) * (logCard I - P.N) ≤ 50 * eps s :=
    R.overhead (sub_nonneg.mpr hc) (by linarith only [R.toGood.wb_le_wa, R.toGood.wa_le])
      (by linarith only [hi])
  rw [channel, rate]
  have hwε := mul_le_mul_of_nonneg_right R.wb_le (eps_nonneg (s := s))
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hpad hw, hwε, R.gain H, R.detour_loss H]
omit H in
private theorem margin :
    233 * eps s + 2000 * τ s + (s : ℝ)^(-7 : ℤ) ≤ (s : ℝ)^(-5 : ℤ) := by
  have k : 2234 * τ s ≤ (s : ℝ)^(-5 : ℤ) := R.absorb (by norm_num) (by decide)
  have h : (s : ℝ)^(-7 : ℤ) ≤ τ s := zpow_le_zpow_right₀ R.one_le (by decide)
  linarith only [h, k, R.eps_le_τ]
theorem channel_budget {m z : ℝ} (hi : logCard I ≤ P.N * (1 + eps s))
    (hm : m ≤ P.N / (s : ℝ)^30) (hd : logCard P.Msg = logCard I + (m + z)) :
    5 * logCard P.Rail + 3 * eps s +
      (((dist g.o g.t + 100 * P.h^2) * m + P.channel g s L) +
        (dist g.o g.t * z + 20 * eps s))
      ≤ P.aim g - (s : ℝ)^(-7 : ℤ) := by
  have hu : (50 * P.h^2) * m ≤ 50 * eps s :=
    R.overhead (by positivity) le_rfl (by rw [eps_eq, ← div_eq_mul_inv]; exact hm)
  have hv := R.channel_bound H hi
  rw [N] at hv
  rw [R.aim_eq, hd]
  linarith only [hu, hv, R.margin]
end Regime
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Product ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape MatrixApprox
open scoped Classical
structure Program (P : Shape) (s n : ℕ) where
  I : Type
  M : Type
  Z : Type
  K : Type
  A : Type
  B : Type
  [finI : Fintype I]
  [finM : Fintype M]
  [finZ : Fintype Z]
  [finA : Fintype A]
  [finB : Fintype B]
  [neI : Nonempty I]
  [neM : Nonempty M]
  [neZ : Nonempty Z]
  [neA : Nonempty A]
  [neB : Nonempty B]
  slot : M → K
  mask : Mask n I K
  dim : logCard P.Msg = logCard (I × M × Z)
  label : logCard I ≤ P.N * (1 + eps s)
  work : logCard M ≤ P.N / (s : ℝ)^30
  valid : mask.Valid s (logCard P.A) P.N
  portA : logCard A ≤ √P.N / (s : ℝ)^30
  portB : logCard B ≤ √P.N / (s : ℝ)^30
variable {P : Shape} {s n : ℕ} {g : Scene}
namespace Program
noncomputable instance _inst_ddcc_finI_1 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.I := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finI
noncomputable instance _inst_ddcc_finM_2 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finM
noncomputable instance _inst_ddcc_finZ_3 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.Z := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finZ
noncomputable instance _inst_ddcc_finA_4 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finA
noncomputable instance _inst_ddcc_finB_5 : {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} → {s n : ℕ} → (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n) → Fintype.{0} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.finB
noncomputable instance _inst_ddcc_neI_6 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.I := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neI
noncomputable instance _inst_ddcc_neM_7 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.M := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neM
noncomputable instance _inst_ddcc_neZ_8 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.Z := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neZ
noncomputable instance _inst_ddcc_neA_9 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.A := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neA
noncomputable instance _inst_ddcc_neB_10 : ∀ {P : OAI.NumberTheory.Transcendence.Exponential.Braid.Shape} {s n : ℕ} (self : OAI.NumberTheory.Transcendence.Exponential.Braid.Program P s n), Nonempty.{1} self.B := @_root_.OAI.NumberTheory.Transcendence.Exponential.Braid.Program.neB
variable (D : Program P s n)
abbrev Row := D.M × D.Z
abbrev State := D.I × D.Row
abbrev Path := D.State × D.Row × D.Row × D.B × D.A
namespace Path
variable {D} (p : D.Path)
def start : D.State := p.1
def i : D.I := p.1.1
def m₀ : D.M := p.1.2.1
def z₀ : D.Z := p.1.2.2
def m₁ : D.M := p.2.1.1
def z₁ : D.Z := p.2.1.2
def m₂ : D.M := p.2.2.1.1
def z₂ : D.Z := p.2.2.1.2
def b : D.B := p.2.2.2.1
def a : D.A := p.2.2.2.2
end Path
abbrev Front := Digs n D.mask.e × Digs n D.mask.f
abbrev Back := D.mask.C × Digs n D.mask.e
inductive Key where
  | enter : D.State → P.Msg → Key
  | exit : P.Msg → D.State → Key
  | front : D.A → P.X → D.Front → D.M → D.M → Key
  | back : D.B → P.Y → D.Back → D.M → D.M → Key
  | spineA : D.A → D.Z → D.Z → Key
  | spineB : D.B → D.Z → D.Z → Key
section Gate
variable {k k' : Type} [CommSemiring k] [CommSemiring k'] (q : D.Key → k)
def spine (p : D.Path) :=
  q (.spineA p.a p.z₁ p.z₀) * q (.spineB p.b p.z₂ p.z₁)
def office (w : P.Rail) (t : P.Msg) (p : D.Path) :=
  (if D.slot p.m₁ = D.slot p.m₀ then 1 else 0) *
  (q (.front p.a w.1 (D.mask.front (D.slot p.m₀) p.i) p.m₁ p.m₀) *
   q (.back p.b w.2 (D.mask.back p.i) p.m₂ p.m₁) *
   q (.exit t (p.i, p.m₂, p.z₂)))
def term (w : P.Rail) (t o : P.Msg) (p : D.Path) :=
  D.office q w t p * D.spine q p * q (.enter p.start o)
def gate : P.Gate k := fun w =>
  Matrix.of fun t o => ∑ p, D.term q w t o p
theorem gate_map (f : k →+* k') (w : P.Rail) :
    (D.gate q w).map f = D.gate (f ∘ q) w := by
  ext t o
  simp [gate, term, office, spine, apply_ite f]
end Gate
theorem size : logCard P.Msg = logCard D.I + (logCard D.M + logCard D.Z) := by
  rw [D.dim, logCard_prod, logCard_prod]
variable (R : P.Regime g s n)
include R
theorem paths : logCard D.Path ≤ 5 * logCard P.Msg := by
  have hs : (1 : ℝ) ≤ (s : ℝ)^30 := one_le_pow₀ R.one_le
  have hv : √P.N / (s : ℝ)^30 ≤ logCard P.Msg := calc
    _ ≤ √P.N := div_le_self (by positivity) hs
    _ ≤ P.N := Real.sqrt_le_left R.N_pos.le |>.mpr (le_self_pow₀ (hs.trans R.size) (by decide))
    _ ≤ _ := P.N_le_msg
  conv_lhs => simp only [Path, State, Row, logCard_prod]
  linarith only [D.size, logCard_nonneg D.I, D.portA.trans hv, D.portB.trans hv]
open Tensor
private theorem vertical {x y : Plane} (hd : dist x y ≤ 10 * P.h) {T : Type}
    (hw : logCard T ≤ √P.N / (s : ℝ)^30) :
    dist x y * logCard T ≤ 10 * eps s := calc
  _ ≤ 10 * P.h * (√P.N / (s : ℝ)^30) :=
    mul_le_mul hd hw (logCard_nonneg _) (dist_nonneg.trans hd)
  _ = _ := by rw [eps_eq, mul_assoc, ← mul_div_assoc, R.h_mul, one_div]
variable (q : D.Key → ℂ)
section
variable {X : Type} {V : View X} {p : X → D.Path}
private theorem spine_bill
    (ha : V.Has g.a (fun x => (p x).a))
    (hb : V.Has g.b (fun x => (p x).b))
    (h₀ : V.Has g.o (fun x => (p x).z₀))
    (h₁ : V.Has g.u (fun x => (p x).z₁))
    (h₂ : V.Has g.t (fun x => (p x).z₂)) :
    Bill V (fun x => D.spine q (p x)) (dist g.o g.t * logCard D.Z + 20 * eps s) := by
  apply Bill.mono
  · apply Bill.send hb g.v
    intro _ u hb'
    exact (Bill.duo (ha.more u) (h₀.more u) (h₁.more u)
      (fun z a y => q (.spineA a z y))).mul
      (Bill.duo (h₂.more u) (h₁.more u) hb' (fun b y z => q (.spineB b y z)))
  · rw [dist_comm g.t g.v, ← R.spine]
    linarith only [vertical R R.port_a D.portA, vertical R R.port_b D.portB]
private theorem office_bill [NeZero n] {w : X → P.Rail} {t : X → P.Msg}
    (hx : V.Has g.a (fun x => (w x).1))
    (hy : V.Has g.b (fun x => (w x).2))
    (ht : V.Has g.t t)
    (ha : V.Has g.a (fun x => (p x).a))
    (hb : V.Has g.b (fun x => (p x).b))
    (hi : V.Has g.o (fun x => (p x).i))
    (h₀ : V.Has g.o (fun x => (p x).m₀))
    (h₁ : V.Has g.a (fun x => (p x).m₁))
    (h₂ : V.Has g.t (fun x => (p x).m₂))
    (hz : V.Has g.t (fun x => (p x).z₂)) :
    Bill V (fun x => D.office q (w x) (t x) (p x))
      ((dist g.o g.t + 100 * P.h^2) * logCard D.M + P.channel g s D.mask) := by
  apply Bill.mono
  · apply Bill.send h₀ g.a
    intro _ i a₀
    apply Bill.send (h₁.more i) g.r
    intro _ j r₁
    apply Bill.send r₁ g.b
    intro _ k b₁
    have kji := k.trans (j.trans i)
    apply Bill.send (h₂.more kji) g.b
    intro _ l b₂
    have af := (((h₁.more i).pair a₀).more ((l.trans k).trans j))
    unfold office
    apply Bill.check (af.map fun z => D.slot z.1 = D.slot z.2)
    intro _ m he
    have ml := m.trans l
    have all := ml.trans kji
    apply R.transmit D.mask (hi.more all) ((h₀.more all).map D.slot)
      (((r₁.more (ml.trans k)).map D.slot).congr he)
      (((b₁.more ml).map D.slot).congr he)
    intro _ u ha' hb' ht'
    have last := u.trans all
    have fa := (((ha.pair hx).more last).pair (ha'.pair (af.more (u.trans m)))).map
      fun z => q (.front z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    have bf := (b₂.pair (b₁.more l)).more (u.trans m)
    have fb := (((hb.pair hy).more last).pair (hb'.pair bf)).map
      fun z => q (.back z.1.1 z.1.2 z.2.1 z.2.2.1 z.2.2.2)
    have ft := ((ht.more last).pair (ht'.pair ((h₂.pair hz).more last))).map
      fun z => q (.exit z.1 z.2)
    exact ((Bill.of_has fa).mul_has fb).mul_has ft
  · rw [dist_comm g.t g.b]
    linarith only [mul_le_mul_of_nonneg_right R.work (logCard_nonneg D.M)]
end
theorem price [NeZero n] (f : P.Frame ℂ) :
    Bill (P.view g) (P.run f (D.gate q)) (P.aim g - (s : ℝ)^(-7 : ℤ)) := by
  have hcore : ∀ V : View P.Panel, V.Has g.o (fun z => z.o) → V.Has g.t (fun z => z.t) →
      V.Has g.a (fun z => z.w.1) → V.Has g.b (fun z => z.w.2) →
      Bill V (fun z => D.gate q z.w z.t z.o)
        (((dist g.o g.t + 100 * P.h^2) * logCard D.M + P.channel g s D.mask) +
          (dist g.o g.t * logCard D.Z + 20 * eps s)) := by
    intro V ho ht hx hy
    let aux : Layout Plane D.Path :=
      (Layout.atom g.o _).prod <|
      ((Layout.atom g.a _).prod (Layout.atom g.u _)).prod <|
      (Layout.atom g.t _).prod <|
      (Layout.atom g.b _).prod (Layout.atom g.a _)
    change Bill V (fun z => ∑ p : D.Path,
      D.office q z.w z.t p * D.spine q p * q (.enter p.start z.o)) _
    refine Bill.sum aux ?_
    let W := V.add aux
    have h₀ : W.Has g.o (fun z => z.2.start) := fun _ _ _ _ h => h.2.1 rfl
    have hm : W.Has g.a (fun z => z.2.m₁) := fun _ _ _ _ h => h.2.2.1.1 rfl
    have hz : W.Has g.u (fun z => z.2.z₁) := fun _ _ _ _ h => h.2.2.1.2 rfl
    have h₂ : W.Has g.t (fun z => (z.2.m₂, z.2.z₂)) := fun _ _ _ _ h => h.2.2.2.1 rfl
    have hb : W.Has g.b (fun z => z.2.b) := fun _ _ _ _ h => h.2.2.2.2.1 rfl
    have ha : W.Has g.a (fun z => z.2.a) := fun _ _ _ _ h => h.2.2.2.2.2 rfl
    have h1 := D.office_bill R q (p := Prod.snd) (w := fun z => z.1.w)
      hx.up hy.up ht.up ha hb h₀.fst h₀.snd.fst hm h₂.fst h₂.snd
    have h2 := D.spine_bill R q ha hb h₀.snd.snd hz h₂.snd
    exact (h1.mul h2).mul_has ((h₀.pair ho.up).map fun z => q (.enter z.1 z.2))
  exact Bill.mono (R.direct f (D.gate q) hcore) (R.channel_budget D.valid D.label D.work D.size)
omit R
private theorem collapse (F : D.State → ℂ) (i : D.I) (h : ∀ i' r, i' ≠ i → F (i', r) = 0) :
    ∑ c, F c = ∑ r, F (i, r) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
  · exact fun _ _ hi => Finset.sum_eq_zero fun _ _ => h _ _ hi
  · simp
private theorem expand (w : P.Rail)
    {A B : Matrix D.State D.State ℂ}
    (ha : ∀ i' m' z' i m z, A (i', m', z') (i, m, z) =
      if i' = i ∧ D.slot m' = D.slot m then
        ∑ p, q (.front p w.1 (D.mask.front (D.slot m) i) m' m) * q (.spineA p z' z)
      else 0)
    (hb : ∀ i' m' z' i m z, B (i', m', z') (i, m, z) =
      if i' = i then
        ∑ p, q (.back p w.2 (D.mask.back i) m' m) * q (.spineB p z' z)
      else 0)
    {i : Matrix D.State P.Msg ℂ} {j : Matrix P.Msg D.State ℂ}
    (hi : ∀ c o, i c o = q (.enter c o)) (hj : ∀ t c, j t c = q (.exit t c)) :
    j * B * A * i = D.gate q w := by
  ext t o
  simp only [gate, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨k, m, z⟩ _
  rw [D.collapse _ k]
  swap
  · rintro _ ⟨_, _⟩ h
    simp [ha, h]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m', z'⟩ _
  rw [D.collapse _ k]
  swap
  · rintro _ ⟨_, _⟩ h
    simp [hb, h]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  rintro ⟨m'', z''⟩ _
  rw [hi, hj, hb, if_pos rfl, ha, Fintype.sum_prod_type]
  simp only [term, office, spine, Path.a, Path.b, Path.i, Path.start, Path.m₀, Path.m₁, Path.m₂,
    Path.z₀, Path.z₁, Path.z₂, true_and]
  by_cases hslot : D.slot m' = D.slot m
  · simp only [hslot, ↓reduceIte, one_mul]
    rw [Finset.mul_sum (a := q _), Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp [hslot]
end Program
variable {S : Type} [Fintype S]
theorem CleanNear.fit {a : P.X → Matrix S S ℂ} {b : P.Y → Matrix S S ℂ}
    {r err cap : ℝ}
    (h : CleanNear s n (logCard P.A) P.N r err a b)
    (dim : Nat.card S = Nat.card P.Msg) (lo : err ≤ cap)
    (ha : ∀ x, MatSmall cap (a x)) (hb : ∀ y, MatSmall cap (b y))
    {i : Matrix S P.Msg ℂ} {j : Matrix P.Msg S ℂ}
    (hi : MatSmall 0 i) (hj : MatSmall 0 j) :
    ∃ (D : Program P s n) (q : D.Key → ℂ), ∀ w : P.Rail,
      Near (2*r) (err + cap + 3 * logCard S + 2)
        (j * b w.2 * a w.1 * i) (D.gate q w) := by
  obtain ⟨I, M, Z, K, _, _, _, slot, mask, label, work, valid, A, B, g₀, g₁, g₂,
    ⟨Pa, _, _, portA, u, v, hu⟩, ⟨Pb, _, _, portB, u', v', hu'⟩, ea, eb⟩ := h
  have hd : Nat.card P.Msg = Nat.card (I × M × Z) := by
    rw [← dim, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, g₀.card]
  obtain ⟨e⟩ := Finite.card_eq.mp hd
  let c := e (Classical.ofNonempty)
  let D : Program P s n := {
    I, M, Z, K, A := Pa, B := Pb, slot, mask
    neI := ⟨c.1⟩, neM := ⟨c.2.1⟩, neZ := ⟨c.2.2⟩
    dim := logCard_congr e
    label, work, valid, portA, portB }
  let q : D.Key → ℂ
    | .enter l o => (g₀.mat * i) l o
    | .exit t l => (j * g₂.inv) t l
    | .front p x h m' m => u p x h m' m
    | .back p y h m' m => u' p y h m' m
    | .spineA p z' z => v p z' z
    | .spineB p z' z => v' p z' z
  refine ⟨D, q, fun w => ?_⟩
  have prod := ((((eb w.2).mul (ea w.1) (hb _) (ha _)).mul_left hj).mul_right hi)
  have eq :
      j * ((g₂.inv * B w.2 * g₁.mat) * (g₁.inv * A w.1 * g₀.mat)) * i =
        (j * g₂.inv) * B w.2 * A w.1 * (g₀.mat * i) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g₁.mat, g₁.mat_inv, Matrix.one_mul]
  simp only [and_true] at hu'
  rw [eq, D.expand q w (hu w.1) (hu' w.2) (fun _ _ => rfl) (fun _ _ => rfl)] at prod
  rw [Matrix.mul_assoc j, two_mul]
  refine prod.mono le_rfl ?_
  rw [max_eq_left (max_le (add_comm cap err).le (add_le_add le_rfl lo)),
    logCard, Nat.card_eq_fintype_card]
  exact le_of_eq (by ring)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Sample ===
section
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape MatrixApprox Arith Tensor Tensor.Dual
namespace Sample
abbrev Poly := MvPolynomial ℂ qbar
abbrev free : ℂ → Poly := MvPolynomial.X
abbrev coeff : qbar →+* Poly := MvPolynomial.C
abbrev embed : qbar →+* ℂ := qbar.val.toRingHom
def actual : Poly →+* ℂ := MvPolynomial.eval₂Hom embed id
theorem actual_free (z : ℂ) : actual (free z) = z :=
  MvPolynomial.eval₂Hom_X' ..
theorem actual_coeff (z : qbar) : actual (coeff z) = z :=
  MvPolynomial.eval₂Hom_C ..
abbrev Grid (x : ℂ → qbar) := ∀ z, IsOfFinOrder (x z)
abbrev eval (x : ℂ → qbar) := MvPolynomial.eval x
theorem eval_coeff (x : ℂ → qbar) (z : qbar) : eval x (coeff z) = z :=
  MvPolynomial.eval_C ..
def Bound (v : Emb qbar) (p : Poly) (a : ℝ) :=
  ∀ ⦃x⦄, Grid x → v.abv (eval x p) ≤ Real.exp a
variable {v : Emb qbar} {p q : Poly} {a b : ℝ}
namespace Bound
theorem mono (h : Bound v p a) (e : a ≤ b) : Bound v p b :=
  fun _ hx => (h hx).trans (Real.exp_le_exp.mpr e)
theorem zero : Bound v 0 a := by
  intro x _
  rw [map_zero, map_zero]
  exact (Real.exp_pos _).le
theorem one : Bound v 1 0 := by
  intro x _
  simp
theorem mul (h : Bound v p a) (k : Bound v q b) : Bound v (p*q) (a+b) := by
  intro x hx
  rw [map_mul]
  exact v.abv_mul_le (h hx) (k hx)
theorem mul₀ (h : Bound v p 0) (k : Bound v q a) : Bound v (p*q) a :=
  (h.mul k).mono (zero_add _).le
theorem add (h : Bound v p a) (k : Bound v q a) :
    Bound v (p+q) (v.arch (Real.log 2) + a) := by
  intro x hx
  rw [map_add]
  exact v.abv_add_le (h hx) (k hx)
theorem sum {I : Type} [Fintype I] {p : I → Poly} (h : ∀ i, Bound v (p i) a) :
    Bound v (∑ i, p i) (v.arch (logCard I) + a) := by
  intro x hx
  rw [map_sum, logCard, Nat.card_eq_fintype_card]
  exact v.abv_sum_le (fun i _ => h i hx)
theorem matMul {I J K : Type} [Fintype J]
    {A : Matrix I J Poly} {B : Matrix J K Poly}
    (h : ∀ i j, Bound v (A i j) a) (k : ∀ j t, Bound v (B j t) b)
    (i : I) (t : K) :
    Bound v ((A * B) i t) (v.arch (logCard J) + (a+b)) :=
  sum (fun j => (h i j).mul (k j t))
theorem coeff {z : qbar} (h : v.abv z ≤ Real.exp a) : Bound v (coeff z) a := by
  intro x _
  rw [eval_coeff]
  exact h
theorem free (z : ℂ) : Bound v (free z) 0 := by
  intro x hx
  rw [show eval x (Sample.free z) = x z from MvPolynomial.eval_X .., Real.exp_zero,
    ← v.norm_hom]
  have h : IsOfFinOrder (v.hom (x z)) := v.hom.toMonoidHom.isOfFinOrder (hx z)
  exact h.norm_eq_one.le
end Bound
def archAt (σ : qbar →+* ℂ) : Emb qbar := ⟨none, σ⟩
theorem archAt_arch (σ : qbar →+* ℂ) (a : ℝ) : (archAt σ).arch a = a :=
  if_pos rfl
theorem grid_free {x : ℂ → qbar} (hx : Grid x) (σ : qbar →+* ℂ) (z : ℂ) :
    ‖(σ.comp (eval x)) (free z)‖ ≤ Real.exp 0 :=
  Bound.free (v := archAt σ) z hx
theorem packet_of_poly {I : Type} {L : Layout Plane I} {price B : ℝ} (T : I → Poly)
    (ht : ∀ i v, Bound v (T i) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ : Poly →+* ℂ, TP L (σ ∘ T) price) :
    actual ∘ T ∈ packet L B price := by
  refine mem_packet_of_grid T ?_ id
  intro x hx
  refine ⟨?_, ?_, fun σ => hc (σ.comp _)⟩
  · intro i
    refine (Emb.isIntegral_iff _).mpr fun v hv => ?_
    simpa only [Emb.arch, if_neg hv, Real.exp_zero] using! ht i v hx
  · intro σ i
    rw [Real.rpow_def_of_pos (by norm_num)]
    simpa only [archAt_arch] using! ht i (archAt σ) hx
variable {P : Shape}
def sample (f : P.Frame ℂ) (G : P.Gate Poly) : P.Panel → Poly :=
  P.run (free ∘ f) G
theorem bound_sample (f : P.Frame ℂ) {G : P.Gate Poly}
    (h : ∀ w t o, Bound v (G w t o) a) (z : P.Panel) :
    Bound v (sample f G z) a := by
  rw [sample, run]
  split
  · exact (((Bound.free _).mul₀ (Bound.free _)).mul₀ (Bound.free _)).mul₀ (h ..)
  · exact Bound.zero
def spec (G : P.Gate Poly) (σ : Poly →+* ℂ) : P.Gate ℂ :=
  fun w => (G w).map σ
theorem spec_add (G H : P.Gate Poly) (σ : Poly →+* ℂ) :
    spec (G+H) σ = spec G σ + spec H σ := by
  funext w
  exact Matrix.ext (fun i j => map_add σ _ _)
theorem map_sample (f : P.Frame ℂ) (G : P.Gate Poly) (σ : Poly →+* ℂ) :
    σ ∘ sample f G = P.run (σ ∘ free ∘ f) (spec G σ) :=
  funext (P.run_map σ _ G)
theorem actual_sample (f : P.Frame ℂ) (G : P.Gate Poly) :
    actual ∘ sample f G = P.run f (spec G actual) := by
  rw [map_sample, show actual ∘ free ∘ f = f from funext (fun _ => actual_free _)]
theorem height_sample (f : P.Frame ℂ) {G : P.Gate Poly} {d : Emb qbar → ℝ} {H : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (d v)) (budget : Emb.Budget d H)
    {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f G) ≤ H :=
  budget.affineHeight_le (fun v z => bound_sample f (h v) z hx)
theorem packet_sample (f : P.Frame ℂ) {G : P.Gate Poly} {g : Scene} {B price : ℝ}
    (h : ∀ v w t o, Bound v (G w t o) (v.arch (Real.log 2 * B)))
    (hc : ∀ σ F, Bill (P.view g) (P.run F (spec G σ)) price) :
    P.run f (spec G actual) ∈ packet (P.layout g) B (price / Real.log 2) := by
  rw [← actual_sample]
  refine packet_of_poly _ (fun z v => bound_sample f (h v) z) ?_
  intro σ
  rw [map_sample]
  exact (hc σ _).tp
theorem actual_mat {I J : Type} (A : Matrix I J ℂ) :
    (A.map free).map actual = A :=
  Matrix.ext (fun _ _ => actual_free _)
theorem low {H : P.Gate ℂ} {r : ℝ} (h : ∀ w, LowRank r (H w)) :
    ∃ G : P.Gate Poly, spec G actual = H ∧
      (∀ σ w, LowRank r (spec G σ w)) ∧
      ∀ v w t o, Bound v (G w t o) (v.arch (logCard (Fin ⌊r⌋₊))) := by
  choose A B hmul using fun w => (h w).factor_fin
  refine ⟨fun w => (A w).map free * (B w).map free, ?_, ?_, ?_⟩
  · funext w
    rw [spec, Matrix.map_mul, actual_mat, actual_mat, hmul]
  · intro σ w
    rw [spec, Matrix.map_mul]
    refine (LowRank.mul ..).mono ?_
    rw [Fintype.card_fin]
    exact Nat.floor_le (h w).nonneg
  · intro v w t o
    exact (Bound.matMul (fun _ _ => Bound.free _) (fun _ _ => Bound.free _) t o).mono
      (by rw [add_zero, add_zero])
end Sample
open Sample
variable {P : Shape} {g : Scene} {s n : ℕ}
namespace Shape
def cut (P : Shape) (s : ℕ) := (s : ℝ)^(-50000 : ℤ) * Nat.card P.Msg
namespace Regime
variable (R : P.Regime g s n)
include R
theorem packet_crude (f : P.Frame ℂ) (H : P.Gate ℂ) {B : ℝ} (hB : 0 ≤ B) :
    P.run f H ∈ packet (P.layout g) B ((P.aim g + 4000) / Real.log 2) := by
  let G : P.Gate Poly := fun w => (H w).map free
  have he : spec G actual = H := funext (fun _ => actual_mat _)
  rw [← he]
  exact packet_sample f (fun v _ _ _ => (Bound.free _).mono (v.arch_nonneg (by positivity)))
    (fun _ _ => R.crude ..)
variable {r : ℝ}
theorem fin_bound (hr : 0 ≤ r) (hc : r ≤ P.cut s) :
    logCard (Fin ⌊r⌋₊) ≤ logCard P.Msg := by
  linarith only [R.rank_tiny hr hc, Real.log_nonneg R.one_le]
theorem rough_rank (f : P.Frame ℂ) {H : P.Gate ℂ} (hc : r ≤ P.cut s)
    (h : ∀ w, LowRank r (H w)) :
    Bill (P.view g) (P.run f H) (P.aim g - 10000 * Real.log s) := by
  have hr := (h Classical.ofNonempty).nonneg
  choose A B e using fun w => (h w).factor_fin
  have : (fun w => A w * B w) = H := funext e
  rw [← this]
  exact R.rough_drop (R.rank_tiny hr hc) f A B
variable (D : Program P s n)
private theorem bound_clean (q : D.Key → ℂ) (v : Emb qbar) (w : P.Rail) (t o : P.Msg) :
    Bound v (D.gate (free ∘ q) w t o) (v.arch (5 * logCard P.Msg)) := by
  refine (Bound.sum (a := 0) ?_).mono (by rw [add_zero]; exact v.arch_mono (D.paths R))
  intro p
  rw [Program.term, Program.office, Program.spine]
  repeat' with_reducible apply Bound.mul₀
  · split
    · exact Bound.one
    · exact Bound.zero
  all_goals exact Bound.free _
theorem packet_clean [NeZero n] (q : D.Key → ℂ) (f : P.Frame ℂ) {H : P.Gate ℂ}
    (hc : r ≤ P.cut s) (h : ∀ w, LowRank r (H w))
    {B : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B) :
    P.run f (D.gate q + H) ∈
      packet (P.layout g) B ((P.aim g - (s : ℝ)^(-8 : ℤ)) / Real.log 2) := by
  obtain ⟨G, hG, lowG, bG⟩ := low h
  let T := D.gate (free ∘ q)
  have m (σ : Poly →+* ℂ) : spec T σ = D.gate (σ ∘ free ∘ q) :=
    funext (fun _ => D.gate_map ..)
  have e : spec (T + G) actual = D.gate q + H := by
    rw [spec_add, m, hG, show actual ∘ free ∘ q = q from funext (fun _ => actual_free _)]
  rw [← e]
  refine packet_sample f ?_ ?_
  · intro v w t o
    have hc' : logCard (Fin ⌊r⌋₊) ≤ 5 * logCard P.Msg := by
      linarith only [R.fin_bound (h w).nonneg hc, logCard_nonneg P.Msg]
    exact ((R.bound_clean D q v w t o).add ((bG v w t o).mono (v.arch_mono hc'))).mono
      (by rw [← v.arch_add]; exact v.arch_mono hB)
  · intro σ f
    rw [spec_add, m, P.run_add]
    exact R.merge R.width (D.price R _ f) (R.rough_rank f hc (lowG σ))
end Regime
def benchmark (P : Shape) (g : Scene) := P.aim g / Real.log 2
def discount (s : ℕ) := (s : ℝ)^(-8 : ℤ)
theorem discount_nonneg : 0 ≤ discount s := by unfold discount; positivity
theorem half_le_log : (1:ℝ)/2 ≤ Real.log 2 := by
  linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
theorem log_le_one : Real.log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
theorem crude_price :
    (P.aim g + 4000) / Real.log 2 ≤ P.benchmark g + 10000 := by
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [half_le_log]
theorem discount_price :
    (P.aim g - discount s) / Real.log 2 ≤ P.benchmark g - discount s := by
  rw [benchmark, sub_div]
  exact sub_le_sub_left (le_div_self discount_nonneg (by positivity) log_le_one) _
variable {S : Type} [Fintype S]
def model (P : Shape) {K : Type} [CommSemiring K]
    (a : P.X → Matrix S S K) (b : P.Y → Matrix S S K)
    (i : Matrix S P.Msg K) (j : Matrix P.Msg S K) (J : P.Gate K) : P.Gate K :=
  fun w => j * b w.2 * a w.1 * i + J w
section Complex
variable {a : P.X → Matrix S S ℂ} {b : P.Y → Matrix S S ℂ}
theorem Reach.model_exists {r err : ℝ} (h : P.Reach r err a b) :
    ∃ (f : P.Frame ℂ) (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ) (J : P.Gate ℂ),
      (∀ w, LowRank (2*r) (J w)) ∧
      ∀ z, ‖P.goal z - P.run f (P.model a b i j J) z‖ ≤ Real.exp err := by
  classical
  obtain ⟨A, B, ha, hb, α, β, γ, i, j, h⟩ := h
  let J : P.Gate ℂ := fun w => j * (B w.2 * A w.1 - b w.2 * a w.1) * i
  let f : P.Frame ℂ := Sum.elim α (Sum.elim β (fun z => γ z.1 z.2.1 z.2.2))
  refine ⟨f, i, j, J, ?_, ?_⟩
  · intro w
    rw [two_mul]
    exact (((hb _).mul_sub_mul (ha _)).mul_left j).mul_right i
  · have e : P.model a b i j J = fun w => j * B w.2 * A w.1 * i := by
      funext w
      simp [model, J, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [e]
    intro z
    rw [z.goal_eq, norm_sub_rev, run]
    by_cases hp : z.Pass
    · rw [if_pos hp]
      specialize h z.o _ _ _ _ _ _ _ hp.1 hp.2
      unfold Panel.Right
      split
      · rename_i hr
        rw [if_pos hr] at h
        exact h
      · rename_i hr
        rw [if_neg hr] at h
        exact h
    · rw [if_neg hp, if_neg (fun hr => hp (z.pass hr)), sub_self, norm_zero]
      exact (Real.exp_pos _).le
theorem run_close {f : P.Frame ℂ} {H G : P.Gate ℂ} {e : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ Real.exp 0) (hc : ∀ w, MatSmall e (H w - G w)) (z : P.Panel) :
    ‖P.run f H z - P.run f G z‖ ≤ Real.exp e := by
  rw [run, run]
  split
  · rw [← mul_sub, ← Matrix.sub_apply]
    exact (norm_mul_le_exp
      (norm_mul_le_exp (norm_mul_le_exp (hf _) (hf _)) (hf _)) (hc ..)).trans
      (by simp)
  · simpa using (Real.exp_pos e).le
theorem Regime.close_model [NeZero n] (R : P.Regime g s n)
    {i : Matrix S P.Msg ℂ} {j : Matrix P.Msg S ℂ} {J : P.Gate ℂ} {f : P.Frame ℂ}
    (dim : Nat.card S = Nat.card P.Msg)
    (hi : MatSmall 0 i) (hj : MatSmall 0 j) (hf : ∀ l, ‖f l‖ ≤ Real.exp 0)
    {r r' e cap : ℝ}
    (hJ : ∀ w, LowRank r (J w))
    (ha : ∀ x, MatSmall cap (a x)) (hb : ∀ y, MatSmall cap (b y))
    (cl : CleanNear s n (logCard P.A) P.N r' e a b) (he : e ≤ cap)
    (hc : r + 2*r' ≤ P.cut s)
    {B Q : ℝ} (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ packet (P.layout g) B (P.benchmark g - discount s),
      ∀ z, ‖P.run f (P.model a b i j J) z - U z‖ ≤ (2:ℝ) ^ (-Q) := by
  obtain ⟨D, q, h⟩ := cl.fit dim he ha hb hi hj
  unfold Near at h
  choose X low small using h
  have hJX (w) : LowRank (r + 2*r') ((J+X) w) := (hJ w).add (low w)
  refine ⟨_, packet_mono le_rfl discount_price (R.packet_clean D q f hc hJX hB), ?_⟩
  intro z
  rw [Real.rpow_def_of_pos (by norm_num)]
  refine run_close hf (fun w => ?_) z
  rw [model, Pi.add_apply, Pi.add_apply, add_comm (J w) (X w), ← add_assoc,
    add_sub_add_right_eq_sub, ← sub_sub]
  exact (small w).mono hQ
end Complex
variable (a : P.X → Matrix S S qbar) (b : P.Y → Matrix S S qbar)
  (i : Matrix S P.Msg ℂ) (j : Matrix P.Msg S ℂ)
def template (J : P.Gate Poly) : P.Gate Poly :=
  P.model (fun x => (a x).map coeff) (fun y => (b y).map coeff) (i.map free) (j.map free) J
theorem spec_template (J : P.Gate Poly)
    {σ : Poly →+* ℂ} {ι : qbar →+* ℂ} (h : ∀ z, σ (coeff z) = ι z) :
    spec (template a b i j J) σ =
      P.model (fun x => (a x).map ι) (fun y => (b y).map ι)
        ((i.map free).map σ) ((j.map free).map σ) (spec J σ) := by
  have m (A : Matrix S S qbar) : (A.map coeff).map σ = A.map ι :=
    Matrix.ext (fun _ _ => h _)
  funext w
  rw [spec, template, model, Matrix.map_add, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, m, m]
  · rfl
  · exact map_add σ
abbrev stack {X : Type} (a : X → Matrix S S qbar) :=
  fun t : X × S × S => a t.1 t.2.1 t.2.2
theorem height_template {h : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    {J : P.Gate Poly}
    (hJ : ∀ v w t o, Bound v (J w t o) (v.arch (logCard S)))
    (f : P.Frame ℂ) {x : ℂ → qbar} (hx : Grid x) :
    affineHeight (eval x ∘ sample f (template a b i j J)) ≤
      Real.log 2 + 3 * logCard S + 2 * h := by
  have a_fin := Set.finite_range (stack a)
  have b_fin := Set.finite_range (stack b)
  have ba := (Emb.Budget.logsAff a_fin).mono ha
  have bb := (Emb.Budget.logsAff b_fin).mono hb
  have bs := Emb.Budget.arch (K := qbar) (logCard_nonneg S)
  have tinc := bs.add ((bs.add ((bs.add (Emb.Budget.zero.add bb)).add ba)).add Emb.Budget.zero)
  have total := (Emb.Budget.arch (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).add tinc
  refine height_sample _ ?_ (total.mono (le_of_eq (by ring))) hx
  intro v w t o
  rw [template, model, Matrix.add_apply]
  refine Bound.add (Bound.matMul (Bound.matMul (Bound.matMul ?_ ?_) ?_) ?_ _ _) ?_
  · exact fun _ _ => Bound.free _
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff b_fin (w.2, k, l))
  · exact fun k l => Bound.coeff (v.abv_le_exp_logsAff a_fin (w.1, k, l))
  · exact fun _ _ => Bound.free _
  · exact (hJ v w t o).mono (by linarith only [ba.nonneg v, bb.nonneg v, bs.nonneg v])
theorem Regime.sample_witness [NeZero n]
    (R : P.Regime g s n)
    (dim : Nat.card S = Nat.card P.Msg)
    {r r' err e h cap B H δ Q : ℝ}
    (ha : affineHeight (stack a) ≤ h)
    (hb : affineHeight (stack b) ≤ h)
    (reach : P.Reach r err (fun x => (a x).map (↑)) (fun y => (b y).map (↑)))
    (save : Often δ (fun σ =>
      let a' x := (a x).map (fun z => (σ z : ℂ))
      let b' y := (b y).map (fun z => (σ z : ℂ))
      (∀ x, MatSmall cap (a' x)) ∧
      (∀ y, MatSmall cap (b' y)) ∧
      CleanNear s n (logCard P.A) P.N r' e a' b'))
    (he : e ≤ cap) (hr' : 0 ≤ r')
    (hc : 2*r + 2*r' ≤ P.cut s)
    (hB₀ : 0 ≤ B)
    (hB : Real.log 2 + 5 * logCard P.Msg ≤ Real.log 2 * B)
    (hH : Real.log 2 + 3 * logCard S + 2 * h ≤ H)
    (hQ : e + cap + 3 * logCard S + 2 ≤ Real.log 2 * -Q) :
    ∃ U ∈ zcl {V | ∃ T, Saving (P.layout g) B (P.benchmark g + 10000)
          (P.benchmark g - discount s) H δ Q T ∧ (fun z => (T z : ℂ)) = V},
      ∀ z, ‖P.goal z - U z‖ ≤ Real.exp err := by
  obtain ⟨f, i, j, M, hM, near⟩ := reach.model_exists
  obtain ⟨J, hJ, lowJ, boundJ⟩ := low hM
  let G := template a b i j J
  refine ⟨actual ∘ sample f G, mem_zcl_of_map_grid embed (sample f G) _
    (fun _ => infinite_roots qbar) ?_ id, ?_⟩
  swap
  · rw [actual_sample, spec_template (ι := embed) _ _ _ _ _ actual_coeff,
      actual_mat, actual_mat, hJ]
    exact near
  intro x hx
  refine ⟨eval x ∘ sample f G, ⟨?_, ?_, ?_⟩, rfl⟩
  · change (embed.comp (eval x)) ∘ sample f G ∈ _
    rw [map_sample]
    exact packet_mono le_rfl crude_price (R.packet_crude _ _ hB₀)
  · have hm := R.fin_bound (hM Classical.ofNonempty).nonneg (by linarith only [hc, hr'])
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]] at hm
    exact (height_template _ _ _ _ ha hb
      (fun v w t o => (boundJ v w t o).mono (v.arch_mono hm)) f hx).trans hH
  · refine save.mono le_rfl ?_
    rintro σ ⟨ha', hb', cl⟩
    let ι := embed.comp σ.toAlgHom.toRingHom
    let φ := ι.comp (eval x)
    change ∃ U ∈ packet (P.layout g) _ _, ∀ z, ‖(φ ∘ sample f G) z - U z‖ ≤ _
    have maps (z) : φ (coeff z) = ι z := congrArg ι (eval_coeff x z)
    rw [map_sample, spec_template _ _ _ _ _ maps]
    exact R.close_model dim (fun _ _ => grid_free hx ι _) (fun _ _ => grid_free hx ι _)
      (fun _ => grid_free hx ι _) (lowJ φ) ha' hb' cl he hc hB hQ
end Shape
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end
end

-- === MOD: OAI.NumberTheory.Transcendence.Exponential.Braid.Obstruction ===
section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Braid
open Shape Tensor Tensor.Dual Filter
def L (D : ℝ) := D ^ (0.0001 : ℝ)
def precision (D : ℝ) := D ^ (0.1 : ℝ)
def θ (s : ℕ) := ((s : ℝ)^20)⁻¹
def B (D : ℝ) := (L D)^2
def H (s : ℕ) (D : ℝ) := (s : ℝ)^101 * D
def Q (s : ℕ) (D : ℝ) := (s : ℝ)^300 * D
structure Scales (s : ℕ) (D : ℝ) : Prop where
  big : 10^10 ≤ (s : ℝ)
  lo : 1 ≤ D
  wide : (s : ℝ) ≤ L D
theorem eventually_scales :
    ∀ᶠ s : ℕ in atTop, ∀ᶠ D : ℝ in atTop, Scales s D := by
  filter_upwards [eventually_ge_atTop (10^10)] with s hs
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.0001)).eventually
      (eventually_ge_atTop (s : ℝ))] with D lo w
  exact ⟨by exact_mod_cast hs, lo, w⟩
variable {s : ℕ} {D : ℝ} (h : Scales s D)
include h
namespace Scales
theorem one_le : 1 ≤ (s : ℝ) := by linarith only [h.big]
theorem pos : 0 < (s : ℝ) := zero_lt_one.trans_le h.one_le
theorem Dpos : 0 < D := zero_lt_one.trans_le h.lo
theorem Lone : 1 ≤ L D := h.one_le.trans h.wide
theorem Lpos : 0 < L D := h.pos.trans_le h.wide
theorem precision_le : precision D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.1:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)
theorem L_le : L D ≤ D :=
  (Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num : (0.0001:ℝ) ≤ 1)).trans_eq
    (Real.rpow_one D)
theorem precision_pos : 0 < precision D := Real.rpow_pos_of_pos h.Dpos _
theorem B_big : 10000 ≤ B D :=
  le_trans (by linarith only [h.big, h.wide]) (le_self_pow₀ h.Lone (by decide))
theorem B_room : 23 * L D ≤ Real.log 2 * B D := by
  have hl : 46 ≤ L D := by linarith only [h.big, h.wide]
  rw [B]
  linarith only [mul_le_mul_of_nonneg_right hl h.Lpos.le,
    mul_le_mul_of_nonneg_right half_le_log (sq_nonneg (L D))]
theorem discount_pos : 0 < discount s := zpow_pos h.pos _
theorem discount_le : discount s ≤ 1 :=
  (zpow_le_zpow_right₀ h.one_le (by decide : (-8:ℤ) ≤ 0)).trans_eq (zpow_zero _)
theorem θpos : 0 < θ s := inv_pos.mpr (pow_pos h.pos _)
theorem θle : θ s ≤ 1/4 := by
  rw [θ, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact le_trans (by linarith only [h.big]) (le_self_pow₀ h.one_le (by decide))
theorem rate : 10^4 * √(θ s) * 10000 ≤ discount s := by
  have hs := h.pos
  rw [θ, Real.sqrt_inv, show (20:ℕ) = 10*2 from rfl, pow_mul,
    Real.sqrt_sq (by positivity), discount, zpow_neg, zpow_ofNat]
  field_simp
  have hsq : (s : ℝ) ≤ (s : ℝ)^2 := le_self_pow₀ h.one_le (by decide)
  linarith only [hsq, h.big]
theorem ref_room :
    10^10 * B D * B D / discount s ≤ precision D * θ s := by
  have hl := h.Lpos
  have hs := h.pos
  rw [θ, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hs _),
    discount, zpow_neg, zpow_ofNat, div_inv_eq_mul, B]
  calc
    _ ≤ L D * (L D)^2 * (L D)^2 * (L D)^8 * (L D)^20 := by
        gcongr
        · exact h.big.trans h.wide
        · exact h.wide
        · exact h.wide
    _ = (L D)^33 := by ring
    _ ≤ _ := by
      rw [L, precision, ← Real.rpow_mul_natCast h.Dpos.le]
      exact Real.rpow_le_rpow_of_exponent_le h.lo (by norm_num)
theorem H_lower : D ≤ H s D :=
  le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
theorem Hpos : 0 < H s D := h.Dpos.trans_le h.H_lower
theorem Qpos : 0 < Q s D := mul_pos (pow_pos h.pos _) h.Dpos
theorem save_room :
    10^10 * B D * B D / discount s + 10^4 * H s D ≤ (1/s) * Q s D * θ s := by
  have c := h.ref_room.trans ((mul_le_of_le_one_right h.precision_pos.le
    (h.θle.trans (by norm_num))).trans (h.precision_le.trans h.H_lower))
  have hs := h.pos
  calc
    _ ≤ (1 + 10^4) * H s D := by rw [add_mul, one_mul]; gcongr
    _ ≤ (s : ℝ) * H s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Hpos.le
    _ = (s : ℝ)^102 * D := by rw [H]; ring
    _ ≤ (s : ℝ)^279 * D :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
    _ = _ := by rw [Q, θ]; field_simp
theorem height {l : ℝ} (hl : l ≤ L D) :
    Real.log 2 + 3*l + 2 * ((s : ℝ)^100 * D) ≤ H s D := by
  have b : D ≤ (s : ℝ)^100 * D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have k : (6:ℝ) ≤ s := by linarith only [h.big]
  rw [H]
  linarith only [b, mul_le_mul_of_nonneg_right k (h.Dpos.le.trans b),
    log_le_one, hl.trans h.L_le, h.lo]
theorem save_precision {l : ℝ} (hl : l ≤ L D) :
    - ((s : ℝ)^2000000 * D) + (s : ℝ)^200 * D + 3*l + 2 ≤ Real.log 2 * -Q s D := by
  have a : D ≤ Q s D :=
    le_mul_of_one_le_left h.Dpos.le (one_le_pow₀ h.one_le)
  have b : (s : ℝ)^200 * D ≤ Q s D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  have k : 7 * Q s D ≤ (s : ℝ)^2000000 * D := calc
    _ ≤ (s : ℝ) * Q s D := mul_le_mul_of_nonneg_right (by linarith only [h.big]) h.Qpos.le
    _ = (s : ℝ)^301 * D := by rw [Q]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one_le (by decide)) h.Dpos.le
  linarith only [a, b, k, hl.trans h.L_le, h.lo, mul_le_mul_of_nonneg_right log_le_one h.Qpos.le]
theorem ref_precision :
    Real.exp (-(D ^ (0.1 : ℝ))) ≤ (2 : ℝ) ^ (-precision D) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), mul_neg, Real.exp_le_exp, neg_le_neg_iff]
  exact mul_le_of_le_one_left h.precision_pos.le log_le_one
end Scales
variable {P : Shape} {g : Scene} {n : ℕ} (R : P.Regime g s n)
include R
omit h in
theorem cut_room :
    2 * ((s : ℝ)^(-1000000 : ℤ) * Nat.card P.Msg) +
      2 * ((s : ℝ)^(-2000000 : ℤ) * Nat.card P.Msg) ≤ P.cut s := by
  rw [cut, ← mul_assoc, ← mul_assoc, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [R.absorb (c := 4) (by norm_num) (by decide : (-1000000:ℤ) < -50000),
    R.absorb (c := 4) (by norm_num) (by decide : (-2000000:ℤ) < -50000)]
variable (small : logCard P.Msg ≤ L D)
include small
theorem format_room : (Nat.card P.Panel : ℝ) ≤ (2:ℝ) ^ B D := by
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact logCard_le_iff_le_exp.mp
    (R.panel_bound.trans ((mul_le_mul_of_nonneg_left small (by norm_num)).trans h.B_room))
theorem cost_room (T : P.Panel → ℂ) :
    TP (P.layout g) T (P.benchmark g + B D) := by
  refine (R.expensive T).tp.mono ?_
  rw [benchmark, add_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]
  linarith only [P.N_le_msg, small, h.B_room, h.Lone]
omit h R small
theorem NoBraid.assemblyStep [Transfer] : NoBraid := by
  filter_upwards [eventually_scales] with s hs
  filter_upwards [hs] with D h
  intro n _ P valid S _ _ dim small A C ha hc reach save
  obtain ⟨g, R⟩ := P.exists_regime valid (by linarith only [h.big])
  have msg : logCard P.Msg ≤ L D := by
    rw [show logCard P.Msg = logCard S by rw [logCard, logCard, dim]]
    exact small
  have hD := h.Dpos
  obtain ⟨U, hU, near⟩ := R.sample_witness (B := B D) (H := H s D) (Q := Q s D)
    A C dim ha hc reach save
    (le_trans (neg_nonpos.mpr (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
      (mul_nonneg (pow_nonneg h.pos.le _) hD.le))
    (mul_nonneg (zpow_nonneg h.pos.le _) (Nat.cast_nonneg _))
    (by rw [dim]; exact cut_room R)
    (by linarith only [h.B_big])
    (by linarith only [h.B_room, msg, log_le_one, h.Lone])
    (h.height small) (h.save_precision small)
  exact Transfer.obstruction (P.isTarget g) R.width
    (by linarith only [h.B_big]) (format_room h R msg)
    h.discount_pos h.discount_le (by norm_num) h.B_big (cost_room h R msg)
    h.θpos h.θle h.rate h.Hpos.le (by positivity) h.Qpos.le h.precision_pos.le
    h.save_room h.ref_room hU (fun z => (near z).trans h.ref_precision)
end OAI.NumberTheory.Transcendence.Exponential.Braid
end
end


theorem OMA.solution : OMA.R_Exponentials_four_exponentials_conjecture_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := fun hT =>
  @OAI.NumberTheory.Transcendence.Exponential.Braid.NoBraid.assemblyStep hT
