import OMAReductions.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1

-- Reduction oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1 of step oeis-a346308.R2.H3.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset Real
open scoped Classical
open OMA.R_oeis_a346308_R2_H3_R1_H2_R1

/-!
Sampling the first denominator at two resolutions

For a positive integer s, take the first q with s D(q) < 1. The simultaneous
pigeonhole bound gives q ≤ s². The integer V s q is the floor of 5 s D(q).
The test C asks whether this first denominator falls in bins 1, 2 or 3.

At time x = log₂ s, this event is exactly membership in one of the disjoint
intervals [max (u(q) - 2) p(q), u(q)). Its length minus its integer count
is the required signed term, with zero contribution at length two.

The integer times from n/2 + 2 through n - 1 give a lower bound on the
integer count. For the length bound use M = 65536 samples per unit time,
with s obtained by taking sixteen integer square roots of 2^j.
Bernoulli's inequality puts M log₂ s between j - 1 and j once s ≥ 2 M.
We can therefore charge all but 2/M of each interval to distinct samples.
Separation by 1/4 bounds the number of intervals by 4(n+1).
The last unit of time costs at most M samples.

Writing d and f for the two counts, the signed loss is at most
f/M - d + 3 + 8(n+1)/M. The two remaining questions concern only
unweighted frequencies of a single integer test.
-/
private lemma iter_floor (b j : ℕ) :
    let v := (Nat.sqrt^[b]) (2^j)
    v^(2^b) ≤ 2^j ∧ 2^j < (v+1)^(2^b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    let x := (Nat.sqrt^[b]) (2^j)
    have hl : (Nat.sqrt x)^2 ≤ x := by rw [sq]; exact Nat.sqrt_le _
    have hu : x+1 ≤ (Nat.sqrt x + 1)^2 := by rw [sq]; exact Nat.lt_succ_sqrt _
    dsimp only
    rw [Function.iterate_succ_apply', pow_succ', pow_mul, pow_mul]
    exact ⟨(Nat.pow_le_pow_left hl _).trans ih.1, ih.2.trans_le (Nat.pow_le_pow_left hu _)⟩

private lemma ratio_pow (x : ℝ) (m : ℕ) (hx : 2*(m:ℝ) ≤ x) :
    (x+1)^m ≤ 2*x^m := by
  have hx0 : 0 ≤ x := by linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hp : 0 < x+1 := by linarith
  have h : -2 ≤ (-1:ℝ)/(x+1) := (le_div_iff₀ hp).mpr (by linarith)
  have h1 : (1:ℝ)/2 ≤ 1 + (m:ℝ) * (-1/(x+1)) := by
    rw [← mul_div_assoc]
    have : -(1:ℝ)/2 ≤ (m:ℝ)*(-1)/(x+1) := (le_div_iff₀ hp).mpr (by linarith)
    linarith
  have h2 := h1.trans (one_add_mul_le_pow h m)
  rw [show 1 + (-1:ℝ)/(x+1) = x/(x+1) by field_simp; ring, div_pow,
    le_div_iff₀ (pow_pos hp m)] at h2
  linarith

private lemma log_two : logb 2 2 = 1 := by
  rw [Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne']

private lemma mesh_point (s m j l : ℕ)
    (hl : 2*m ≤ 2^l) (hj : m*l ≤ j)
    (h : s^m ≤ 2^j ∧ 2^j < (s+1)^m) :
    0 < s ∧ (m:ℝ)*logb 2 s ≤ j ∧ (j:ℝ) ≤ m*logb 2 s + 1 := by
  have hs : 2^l ≤ s := by
    by_contra! hi
    apply h.2.not_ge
    calc
      (s+1)^m ≤ (2^l)^m := Nat.pow_le_pow_left hi m
      _ = 2^(m*l) := by rw [← pow_mul, mul_comm l m]
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide) hj
  have hp : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hpos : 0 < (s:ℝ) := by positivity
  have a : (s:ℝ)^m ≤ 2^j := by exact_mod_cast h.1
  have b : (2:ℝ)^j ≤ 2*(s:ℝ)^m :=
    le_trans (show (2:ℝ)^j ≤ (s+1:ℝ)^m by exact_mod_cast h.2.le)
      (ratio_pow _ _ (by exact_mod_cast hl.trans hs))
  rw [← Real.logb_le_logb (b:=2) (by norm_num) (by positivity) (by positivity),
    Real.logb_pow,Real.logb_pow,log_two,mul_one] at a
  rw [← Real.logb_le_logb (b:=2) (by norm_num) (by positivity) (by positivity),
    Real.logb_mul (by norm_num) (by positivity), Real.logb_pow,Real.logb_pow,
    log_two,mul_one,add_comm] at b
  exact ⟨hp,a,b⟩

-- The integer bins through residual_bin and the two ceiling lemmas are
-- from the defining reduction by @MonMothma1ABY. We adapt joint_bin to
-- scale 5*s and use both directions of the logarithmic comparisons.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/415678
private lemma scaled_root_bin (n M q : ℕ) (hn : 0 < n) :
    let v := Nat.sqrt ((M*q)^2 / n)
    (v:ℝ) ≤ (M:ℝ) * (q * (1/√(n:ℝ))) ∧
      (M:ℝ) * (q * (1/√(n:ℝ))) < v + 1 := by
  intro v
  have hlo : v^2 * n ≤ (M*q)^2 :=
    (Nat.le_div_iff_mul_le hn).mp (by rw [sq]; exact Nat.sqrt_le _)
  have hhi : (M*q)^2 < (v+1)^2 * n :=
    (Nat.div_lt_iff_lt_mul hn).mp (by rw [sq (v+1)]; exact Nat.lt_succ_sqrt _)
  have hlo' : (v:ℝ)^2 * n ≤ ((M:ℝ)*q)^2 := by exact_mod_cast hlo
  have hhi' : ((M:ℝ)*q)^2 < ((v:ℝ)+1)^2 * n := by exact_mod_cast hhi
  rw [← mul_assoc, ← div_eq_mul_one_div]
  have hp : 0 < √(n:ℝ) := by positivity
  rw [le_div_iff₀ hp, div_lt_iff₀ hp]
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  · apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rwa [mul_pow (_+1 : ℝ), Real.sq_sqrt (by positivity)]

private lemma scaled_fold (M v : ℕ) (hM : 0 < M) (x : ℝ) (h : (v:ℝ) < M*x)
    (h' : (M:ℝ)*x < v + 1) :
    let r := v % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro r t
  let m := v / M
  have hr : r < M := Nat.mod_lt _ hM
  have hc : (↑(M - 1 - r) : ℝ) + 1 + r = (M:ℝ) := by
    exact_mod_cast (show M - 1 - r + 1 + r = M by omega)
  have hv : (r:ℝ) + M * (m:ℝ) = v := by exact_mod_cast Nat.mod_add_div v M
  have hp : (0:ℝ) < M := by positivity
  let y := (M:ℝ) * (x - m)
  have h1 : (r:ℝ) < y := by dsimp only [y]; linarith
  have h2 : y < r + 1 := by dsimp only [y]; linarith
  have h3 : (↑(M-1-r):ℝ) < M - y := by linarith
  have h4 : (M:ℝ) - y < ↑(M-1-r) + 1 := by linarith
  have hx : (m:ℝ) < x := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h1
    linarith [(Nat.cast_nonneg (α:=ℝ) r)]
  have hx' : x < (m:ℝ)+1 := by
    apply lt_of_mul_lt_mul_left _ hp.le
    dsimp only [y] at h3
    linarith [(Nat.cast_nonneg (α:=ℝ) (M-1-r))]
  have he : (M:ℝ) * |x - ⌊x + 1/2⌋| = min y (M-y) := by
    by_cases hmid : x < (m:ℝ)+1/2
    · have hz : ⌊x + 1/2⌋ = (m:ℤ) := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_natCast, abs_of_pos (by linarith : 0 < x - m), min_eq_left]
      dsimp only [y]
      nlinarith
    · have hz : ⌊x + 1/2⌋ = (m:ℤ)+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [hz,Int.cast_add,Int.cast_natCast,Int.cast_one,abs_of_neg (by linarith : x - (m+1:ℝ) < 0),
        min_eq_right]
      · dsimp only [y]; ring
      dsimp only [y]
      nlinarith
  rw [he]
  dsimp only [t]
  rw [Nat.cast_min, ← min_add_add_right]
  exact ⟨lt_min ((min_le_left _ _).trans_lt h1) ((min_le_right _ _).trans_lt h3),
    lt_min ((min_le_left _ _).trans_lt h2) ((min_le_right _ _).trans_lt h4)⟩

private lemma residual_bin (n M q : ℕ) (hn : 0 < n)
    (hi : Irrational √(n:ℝ)) (hM : 0 < M) (hq : 0 < q) :
    let x := (q:ℝ) * (1/√(n:ℝ))
    let r := Nat.sqrt ((M*q)^2 / n) % M
    let t := min r (M - 1 - r)
    (t:ℝ) < M * |x - ⌊x + 1/2⌋| ∧ M * |x - ⌊x + 1/2⌋| < t + 1 := by
  intro x r t
  have hx : Irrational x := by
    dsimp only [x]
    rw [one_div]
    exact hi.inv.natCast_mul hq.ne'
  obtain ⟨hl,hu⟩ := scaled_root_bin n M q hn
  exact scaled_fold M _ hM x (hl.lt_of_ne ((hx.natCast_mul hM.ne').ne_nat _).symm) hu

private lemma joint_bin (s q : ℕ) (hs : 0 < s) (hq : 0 < q) :
    let M := 5 * s
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M - 1 - r)
    let v := max (e 2) (e 3)
    let u := fun t : ℝ => q*t - ⌊q*t+1/2⌋
    let D := max |u (1/√2)| |u (1/√3)|
    (v:ℝ) < 5 * (s * D) ∧ 5 * (s * D) < v + 1 := by
  intro M e v u D
  have hm : 0 < M := by dsimp [M]; positivity
  have ha := residual_bin 2 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  have hb := residual_bin 3 M q (by decide)
    (irrational_sqrt_natCast_iff.mpr (by decide +kernel)) hm hq
  norm_num only [Nat.cast_ofNat] at ha hb
  change ((e 2:ℝ) < M * |u (1/√2)| ∧ M * |u (1/√2)| < e 2 + 1) at ha
  change ((e 3:ℝ) < M * |u (1/√3)| ∧ M * |u (1/√3)| < e 3 + 1) at hb
  have hM : (M:ℝ) = 5 * s := by dsimp only [M]; push_cast; rfl
  rw [← mul_assoc, ← hM]
  dsimp only [v,D]
  rw [Nat.cast_max, mul_max_of_nonneg _ _ (by positivity), ← max_add_add_right]
  exact ⟨max_lt (ha.1.trans_le (le_max_left _ _)) (hb.1.trans_le (le_max_right _ _)),
    max_lt (ha.2.trans_le (le_max_left _ _)) (hb.2.trans_le (le_max_right _ _))⟩

private lemma ceil_phase {x : ℝ} (hx : 0 ≤ x) :
    (⌈x⌉₊ : ℝ) = x + Int.fract (-x) := by
  rw [← Int.ceil_toNat, Int.fract, Int.floor_neg,
    ← Int.cast_natCast, Int.toNat_of_nonneg (Int.ceil_nonneg hx), Int.cast_neg]
  ring

private lemma interval_count {p u : ℝ} (hu : 2 ≤ u) (hp : p < u) :
    (#(Ico ⌈max (u-2) p⌉₊ ⌈u⌉₊) : ℝ) =
      min 2 (u-p) - (if u-2 < p then Int.fract (-p) - Int.fract (-u) else 0) := by
  have hb : 0 ≤ max (u-2) p := le_max_of_le_left (by linarith)
  have hc : max (u-2) p ≤ u := max_le (by linarith) hp.le
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono hc), ceil_phase (hb.trans hc), ceil_phase hb]
  split
  · next h => rw [max_eq_right h.le, min_eq_right (by linarith : u-p ≤ 2)]; ring
  · next h =>
      have he : Int.fract (-(u-2)) = Int.fract (-u) := by
        convert Int.fract_add_intCast (-u) 2 using 2
        norm_num
        ring
      rw [max_eq_left (le_of_not_gt h), min_eq_left (by linarith : 2 ≤ u-p),he]
      ring

private lemma scale_test {d s : ℝ} {v : ℕ} (hd : 0 < d) (hs : 0 < s)
    (hv : (v:ℝ) < 5*(s*d) ∧ 5*(s*d) < v+1) :
    (v < 5 ↔ logb 2 s < -logb 2 d) ∧
    (1 ≤ v ∧ v < 4 ↔ -logb 2 d - logb 2 (5/4) - 2 ≤ logb 2 s ∧
      logb 2 s < -logb 2 d - logb 2 (5/4)) := by
  have up (b : ℕ) : v < b ↔ 5*(s*d) < b := by
    constructor
    · intro h
      exact hv.2.trans_le (by exact_mod_cast (show v+1 ≤ b by omega))
    · intro h
      exact_mod_cast hv.1.trans h
  have h₁ : s*d < 1 ↔ logb 2 s < -logb 2 d := by
    rw [← not_le, ← Real.logb_le_logb (b:=2) (by norm_num) (by norm_num) (by positivity),
      Real.logb_one, Real.logb_mul hs.ne' hd.ne']
    constructor <;> intro h <;> linarith
  have he : logb 2 (5/4*(s*d)) = logb 2 (5/4) + (logb 2 s + logb 2 d) := by
    rw [Real.logb_mul (by norm_num) (by positivity),Real.logb_mul hs.ne' hd.ne']
  have ht : logb 2 (1/4) = -2 := by
    rw [show (1:ℝ)/4 = ((2:ℝ)^2)⁻¹ by norm_num, Real.logb_inv, Real.logb_pow,log_two]
    norm_num
  have h₂ := Real.logb_le_logb (b:=2) (x:=1/4) (y:=5/4*(s*d))
    (by norm_num) (by norm_num) (by positivity)
  have h₃ := Real.logb_le_logb (b:=2) (x:=1) (y:=5/4*(s*d))
    (by norm_num) (by norm_num) (by positivity)
  rw [ht,he] at h₂
  rw [Real.logb_one,he] at h₃
  rw [up 5, ← not_lt, up 1, up 4, ← h₁]
  norm_num
  constructor
  · rintro ⟨hl,hu⟩
    have h := h₂.mpr (by linarith)
    have f := mt h₃.mp (by linarith)
    constructor <;> linarith
  · rintro ⟨hl,hu⟩
    have h := h₂.mp (by linarith)
    have f := mt h₃.mpr (by linarith)
    constructor <;> linarith

private lemma first_iff (D : ℕ → ℝ) (V : ℕ → ℕ → ℕ)
    (h0 : D 0 = 0) (hpos : ∀ q, 0 < q → 0 < D q)
    (bin : ∀ s q : ℕ, 0 < s → 0 < q →
      (V s q:ℝ) < 5 * (s * D q) ∧ 5 * (s * D q) < V s q + 1)
    (s : ℕ) (hs : 0 < s) :
    let t := fun q => -logb 2 (D q)
    let u := fun q => t q - logb 2 (5/4)
    let p := fun q => (insert 0 (range q)).sup' (insert_nonempty _ _) t
    (∃ q ∈ Ioc 0 (s*s), 1 ≤ V s q ∧ V s q < 4 ∧ ∀ i ∈ Ioo 0 q, 5 ≤ V s i) ↔
      ∃ q : ℕ, 0 < q ∧ q ≤ s*s ∧ max (u q-2) (p q) ≤ logb 2 s ∧ logb 2 s < u q := by
  intro t u p
  have htest (q : ℕ) (hq : 0 < q) :
      (V s q < 5 ↔ logb 2 s < t q) ∧
      (1 ≤ V s q ∧ V s q < 4 ↔ u q - 2 ≤ logb 2 s ∧ logb 2 s < u q) :=
    scale_test (hpos q hq) (by positivity) (bin s q hs hq)
  have hprev (q : ℕ) : (∀ i ∈ Ioo 0 q, 5 ≤ V s i) ↔ p q ≤ logb 2 s := by
    dsimp only [p]
    rw [Finset.sup'_le_iff]
    constructor
    · intro hall i hi
      by_cases hi0 : i = 0
      · subst i
        change -logb 2 (D 0) ≤ _
        rw [h0,Real.logb_zero,neg_zero, ← Real.logb_one (b:=2)]
        exact (Real.logb_le_logb (by norm_num) (by norm_num) (by positivity)).mpr
          (by exact_mod_cast hs)
      have hiq := mem_range.mp ((mem_insert.mp hi).resolve_left hi0)
      have hip := Nat.pos_of_ne_zero hi0
      exact le_of_not_gt fun h => ((htest i hip).1.mpr h).not_ge
        (hall i (mem_Ioo.mpr ⟨hip,hiq⟩))
    · intro hall i hi
      obtain ⟨hip,hiq⟩ := mem_Ioo.mp hi
      exact le_of_not_gt fun h => ((htest i hip).1.mp h).not_ge
        (hall i (mem_insert_of_mem (mem_range.mpr hiq)))
  constructor
  · rintro ⟨q,hq,hl,hu,hp⟩
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hq
    obtain ⟨hx,hy⟩ := (htest q ha).2.mp ⟨hl,hu⟩
    exact ⟨q,ha,hb,max_le hx ((hprev q).mp hp),hy⟩
  · rintro ⟨q,ha,hb,hl,hu⟩
    obtain ⟨hx,hy⟩ := max_le_iff.mp hl
    obtain ⟨h1,h2⟩ := (htest q ha).2.mpr ⟨hx,hu⟩
    exact ⟨q,mem_Ioc.mpr ⟨ha,hb⟩,h1,h2,(hprev q).mpr hy⟩

private lemma prefix_bound (D : ℕ → ℝ)
    (hpos : ∀ q, 0 < q → 0 < D q)
    (hit : ∀ s : ℕ, 0 < s → ∃ q ∈ Ioc 0 (s*s), (s:ℝ) * D q < 1)
    (s q : ℕ) (hs : 0 < s) :
    let t := fun q => -logb 2 (D q)
    let p := fun q => (insert 0 (range q)).sup' (insert_nonempty _ _) t
    p q ≤ logb 2 s → q ≤ s*s := by
  intro t p hp
  obtain ⟨i,hi,h⟩ := hit s hs
  obtain ⟨hi0,his⟩ := mem_Ioc.mp hi
  have hi' := hpos i hi0
  rw [← not_le, ← Real.logb_le_logb (b:=2) (by norm_num) (by norm_num)
      (by positivity), Real.logb_one, Real.logb_mul (by positivity) hi'.ne'] at h
  by_contra! hbad
  have htime : t i ≤ p q := le_sup' t (mem_insert_of_mem (mem_range.mpr (his.trans_lt hbad)))
  have hh := htime.trans hp
  dsimp only [t] at hh
  linarith

private lemma separation (t : ℕ → ℝ) (i j : ℕ) (h : i < j) :
    let u := fun q => t q - logb 2 (5/4)
    let p := fun q => (insert 0 (range q)).sup' (insert_nonempty _ _) t
    u i + 1/4 ≤ p j := by
  intro u p
  have hlt : logb 2 2 < logb 2 ((5/4:ℝ)^4) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  rw [Real.logb_pow,log_two] at hlt
  norm_num at hlt
  have htime : t i ≤ p j := le_sup' t (mem_insert_of_mem (mem_range.mpr h))
  dsimp only [u]
  linarith

private lemma packing (n : ℕ) (A : Finset ℕ) (p u : ℕ → ℝ)
    (params : ∀ q ∈ A, (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
    (sep : ∀ i j : ℕ, i < j → u i + 1/4 ≤ p j) :
    #A ≤ 4*(n+1) := by
  let f := fun i => ⌈4*u i⌉₊
  have grow (i j : ℕ) (hi : i ∈ A) (hj : j ∈ A) (hij : i < j) : f i < f j := by
    have h := (params i hi).1
    have h0 : 0 ≤ 4*u i := by linarith [Nat.cast_nonneg (α:=ℝ) (n/2)]
    exact Nat.lt_ceil.mpr (by
      dsimp [f]
      linarith [Nat.ceil_lt_add_one h0,sep i j hij,(params j hj).2.2])
  have sub : Set.MapsTo f (A : Set ℕ) ↑(Ioc 0 (4*(n+1))) := by
    intro i hi
    obtain ⟨h1,h2,_⟩ := params i hi
    refine mem_Ioc.mpr ⟨Nat.lt_ceil.mpr ?_,Nat.ceil_le.mpr ?_⟩
    · push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) (n/2)]
    · push_cast
      linarith
  have inj : Set.InjOn f (A : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((grow i j hi hj h).ne he).elim
    · exact h
    · exact ((grow j i hj hi h).ne he.symm).elim
  simpa using card_le_card_of_injOn f sub inj

private lemma coarse_bound (n : ℕ) (p u : ℕ → ℝ) (C : ℕ → Prop) [DecidablePred C]
    (test : ∀ k : ℕ, C (2^k) → ∃ q : ℕ, 0 < q ∧ q ≤ 2^k*2^k ∧
      max (u q-2) (p q) ≤ (k:ℝ) ∧ (k:ℝ) < u q) :
    let A := (Ioc 0 (2^(n+n))).filter (fun q =>
      (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
    (#((Ico (n/2) n).filter (fun k => C (2^k))) : ℝ) ≤
      2 + (∑ q ∈ A, min 2 (u q-p q)) -
        ∑ q ∈ A with u q-2 < p q, (Int.fract (-p q) - Int.fract (-u q)) := by
  intro A
  let I := fun q => Ico ⌈max (u q-2) (p q)⌉₊ ⌈u q⌉₊
  let W := (Ico (n/2) n).filter (fun k => C (2^k))
  have sub : W ⊆ Ico (n/2) (n/2+2) ∪ A.biUnion I := by
    intro k hk
    obtain ⟨hk,hc⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    by_cases hb : k < n/2+2
    · exact mem_union_left _ (mem_Ico.mpr ⟨hl,hb⟩)
    obtain ⟨q,hq,hq',hx,hy⟩ := test k hc
    have hc1 : (↑(n/2 : ℕ):ℝ)+2 ≤ k := by exact_mod_cast le_of_not_gt hb
    have hc2 : (k:ℝ)+1 ≤ n := by exact_mod_cast (show k+1 ≤ n from hu)
    have hqA : q ∈ A := by
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq,hq'.trans ?_⟩,hc1.trans_lt hy,?_,
        ((le_max_right _ _).trans hx).trans_lt hy⟩
      · rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · linarith [(le_max_left _ _).trans hx]
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨q,hqA,mem_Ico.mpr ⟨Nat.ceil_le.mpr hx,Nat.lt_ceil.mpr hy⟩⟩)
  have h : #W ≤ 2 + ∑ q ∈ A, #(I q) := by
    refine (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ card_biUnion_le))
    rw [Nat.card_Ico]
    omega
  have hr : (#W:ℝ) ≤ 2 + ∑ q ∈ A, (#(I q):ℝ) := by exact_mod_cast h
  refine hr.trans_eq ?_
  rw [add_sub_assoc, sum_filter (s:=A) (p:=fun q => u q-2 < p q), ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro q hq
  obtain ⟨ha,_,hb⟩ := (mem_filter.mp hq).2
  exact interval_count (by linarith [Nat.cast_nonneg (α:=ℝ) (n/2)]) hb

private lemma sample_length {p u : ℝ} (hu : 2 ≤ u) (m : ℕ) :
    (m:ℝ) * min 2 (u-p) ≤
      (#(Ico (⌈(m:ℝ) * max (u-2) p⌉₊ + 1) ⌈(m:ℝ) * u⌉₊) : ℝ) + 2 := by
  let x := max (u-2) p
  have hx : 0 ≤ x := le_max_of_le_left (by linarith)
  have he : min 2 (u-p) = u-x := by
    dsimp only [x]
    rcases le_total (u-2) p with h | h
    · rw [max_eq_right h, min_eq_right (by linarith : u-p ≤ 2)]
    · rw [max_eq_left h, min_eq_left (by linarith : 2 ≤ u-p)]
      ring
  let J := Ico (⌈(m:ℝ) * x⌉₊ + 1) ⌈(m:ℝ) * u⌉₊
  have h : ⌈(m:ℝ)*u⌉₊ ≤ #J + ⌈(m:ℝ)*x⌉₊ + 1 := by
    dsimp only [J]
    rw [Nat.card_Ico]
    omega
  have hr : (↑⌈(m:ℝ)*u⌉₊:ℝ) ≤ #J + (↑⌈(m:ℝ)*x⌉₊:ℝ) + 1 := by exact_mod_cast h
  rw [he]
  change (m:ℝ)*(u-x) ≤ (#J:ℝ) + 2
  linarith [Nat.le_ceil ((m:ℝ)*u),Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ)*x by positivity)]

private lemma fine_bound (n m : ℕ) (hm : 0 < m) (A : Finset ℕ) (p u : ℕ → ℝ)
    (W : ℕ → Prop) [DecidablePred W]
    (params : ∀ q ∈ A, (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
    (sep : ∀ i j : ℕ, i < j → u i + 1/4 ≤ p j)
    (test : ∀ q ∈ A, ∀ j : ℕ, m*(n/2) ≤ j →
      (m:ℝ) * max (u q-2) (p q) + 1 ≤ j → (j:ℝ) < m * u q → W j) :
    (m:ℝ) * (∑ q ∈ A, min 2 (u q-p q)) ≤
      (#((Ico (m*(n/2)) (m*n)).filter W) : ℝ) + m + 8 * (n+1:ℝ) := by
  let J := fun q => Ico (⌈(m:ℝ) * max (u q-2) (p q)⌉₊ + 1) ⌈(m:ℝ) * u q⌉₊
  have hm' : 0 < (m:ℝ) := by positivity
  have mem {q j : ℕ} (h : j ∈ J q) :
      (m:ℝ) * max (u q-2) (p q) + 1 ≤ j ∧ (j:ℝ) < m * u q := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp h
    refine ⟨?_,Nat.lt_ceil.mp hu⟩
    have hl' : (↑⌈(m:ℝ) * max (u q-2) (p q)⌉₊:ℝ) + 1 ≤ j := by exact_mod_cast hl
    exact le_trans (add_le_add_left (Nat.le_ceil _) 1) hl'
  have ord (i j k : ℕ) (hik : k ∈ J i) (hjk : k ∈ J j) : ¬ i < j := by
    intro h
    have hle : u i ≤ max (u j-2) (p j) :=
      le_max_of_le_right (by linarith [sep i j h])
    linarith [(mem hik).2,(mem hjk).1,mul_le_mul_of_nonneg_left hle hm'.le]
  have disj : (A : Set ℕ).PairwiseDisjoint J := by
    intro i _ j _ hne
    exact disjoint_left.mpr (fun {k} hik hjk =>
      hne (le_antisymm (le_of_not_gt (ord j i k hjk hik)) (le_of_not_gt (ord i j k hik hjk))))
  have sub : A.biUnion J ⊆ (Ico (m*(n/2)) (m*n)).filter W ∪ Ico (m*n) (m*(n+1)) := by
    intro j hj
    obtain ⟨q,hq,hj⟩ := mem_biUnion.mp hj
    obtain ⟨hl,hu⟩ := mem hj
    obtain ⟨h1,h2,_⟩ := params q hq
    by_cases h : j < m*n
    · have hx : (↑(n/2 : ℕ):ℝ) ≤ max (u q-2) (p q) := le_max_of_le_left (by linarith)
      have hlo : (m:ℝ) * (↑(n/2 : ℕ):ℝ) ≤ j :=
        by linarith [mul_le_mul_of_nonneg_left hx hm'.le]
      have hlo' : m*(n/2) ≤ j := by exact_mod_cast hlo
      exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨hlo',h⟩,test q hq j hlo' hl hu⟩)
    · have hup : (j:ℝ) < m * ((n:ℝ)+1) := hu.trans_le (mul_le_mul_of_nonneg_left h2 hm'.le)
      exact mem_union_right _ (mem_Ico.mpr ⟨le_of_not_gt h,by exact_mod_cast hup⟩)
  have hcount := (card_le_card sub).trans (card_union_le _ _)
  rw [card_biUnion disj,Nat.card_Ico,mul_add,mul_one,Nat.add_sub_cancel_left] at hcount
  have hr : ∑ q ∈ A, (#(J q):ℝ) ≤ (#((Ico (m*(n/2)) (m*n)).filter W) : ℝ) + m :=
    by exact_mod_cast hcount
  have hcard : (#A:ℝ) ≤ 4*(n+1:ℝ) := by exact_mod_cast packing n A p u params sep
  rw [mul_sum]
  calc
    _ ≤ ∑ q ∈ A, ((#(J q):ℝ) + 2) := by
      refine sum_le_sum (fun q hq => ?_)
      have h1 := (params q hq).1
      exact sample_length (by linarith [Nat.cast_nonneg (α:=ℝ) (n/2)]) m
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      linarith

private lemma budget (n d f : ℕ) (length loss : ℝ) (hn : 50000 ≤ n)
    (hd : 309*n ≤ 1000*d) (hf : 10000*f ≤ 3113*(65536*n))
    (hcoarse : (d:ℝ) ≤ 2 + length - loss)
    (hfine : (↑(65536:ℕ):ℝ)*length ≤ (f:ℝ) + (↑(65536:ℕ):ℝ) + 8*(n+1:ℝ)) :
    2000 * loss ≤ 5 * (n:ℝ) := by
  have hd' : 309*(n:ℝ) ≤ 1000 * (d:ℝ) := by exact_mod_cast hd
  have hf' : 10000 * (f:ℝ) ≤ 3113 * (65536*(n:ℝ)) := by exact_mod_cast hf
  have hn' : 50000 ≤ (n:ℝ) := by exact_mod_cast hn
  norm_num only [Nat.cast_ofNat] at hfine
  linarith only [hcoarse,hfine,hd',hf',hn']

private lemma mesh_sqrt (b j l : ℕ) (hl : 2*2^b ≤ 2^l) (hj : (2^b)*l ≤ j) :
    let s := (Nat.sqrt^[b]) (2^j)
    let m : ℕ := 2^b
    0 < s ∧ (m:ℝ)*logb 2 s ≤ j ∧ (j:ℝ) ≤ m*logb 2 s + 1 := by
  exact mesh_point _ (2^b) j l hl hj (iter_floor b j)

private lemma sample_time (s j m : ℕ) (x y : ℝ)
    (h : 0 < s ∧ (m:ℝ) * logb 2 s ≤ j ∧ (j:ℝ) ≤ m * logb 2 s + 1)
    (hm : 0 < m)
    (hl : (m:ℝ) * x + 1 ≤ j) (hu : (j:ℝ) < (m:ℝ)*y) :
    0 < s ∧ x ≤ logb 2 s ∧ logb 2 s < y := by
  have hp : 0 < (m:ℝ) := by positivity
  refine ⟨h.1, le_of_mul_le_mul_left ?_ hp, lt_of_mul_lt_mul_left ?_ hp.le⟩
  · linarith only [hl,h.2.2]
  · exact h.2.1.trans_lt hu

private lemma compare_grids (D : ℕ → ℝ) (C : ℕ → Prop) [DecidablePred C] (R : ℕ → ℕ)
    (hpos : ∀ q, 0 < q → 0 < D q)
    (hit : ∀ s : ℕ, 0 < s → ∃ q ∈ Ioc 0 (s*s), (s:ℝ) * D q < 1)
    (n : ℕ) (hn : 50000 ≤ n) :
  let t := fun q => -logb 2 (D q)
  let u := fun q => t q - logb 2 (5/4)
  let p := fun q => (insert 0 (range q)).sup' (insert_nonempty _ _) t
  let A := (Ioc 0 (2^(n+n))).filter (fun q =>
    (↑(n/2 : ℕ):ℝ) + 2 < u q ∧ u q ≤ (n:ℝ)+1 ∧ p q < u q)
  (∀ s : ℕ, 0 < s →
    (C s ↔ ∃ q : ℕ, 0 < q ∧ q ≤ s*s ∧ max (u q-2) (p q) ≤ logb 2 s ∧ logb 2 s < u q)) →
  (∀ j : ℕ, 65536*(n/2) ≤ j → 0 < R j ∧ (↑(65536:ℕ):ℝ) * logb 2 (R j) ≤ j ∧
    (j:ℝ) ≤ (↑(65536:ℕ):ℝ) * logb 2 (R j) + 1) →
  309*n ≤ 1000 * #((Ico (n/2) n).filter (fun k => C (2^k))) →
  10000 * #((Ico (65536*(n/2)) (65536*n)).filter (fun j => C (R j))) ≤
    3113 * (65536*n) →
  2000 * (∑ q ∈ A with u q-2 < p q, (Int.fract (-p q) - Int.fract (-u q))) ≤ 5 * (n:ℝ) := by
  intro t u p A first mesh hdy hgrid
  have low (k : ℕ) (hc : C (2^k)) :
      ∃ q : ℕ, 0 < q ∧ q ≤ 2^k*2^k ∧ max (u q-2) (p q) ≤ (k:ℝ) ∧ (k:ℝ) < u q := by
    have he : logb 2 (↑(2^k : ℕ):ℝ) = k := by
      push_cast
      rw [Real.logb_pow,log_two,mul_one]
    rw [← he]
    exact (first (2^k) (by positivity)).mp hc
  let W := fun j : ℕ => C (R j)
  have high (q : ℕ) (hq : q ∈ A) (j : ℕ) (hj : 65536*(n/2) ≤ j)
      (hl : (65536:ℝ) * max (u q-2) (p q) + 1 ≤ j)
      (hu : (j:ℝ) < 65536 * u q) : W j := by
    let s := R j
    obtain ⟨hs,hstart,hend⟩ := sample_time s j 65536 (max (u q-2) (p q)) (u q)
      (mesh j hj) (by decide) (by norm_num only [Nat.cast_ofNat]; exact hl)
        (by norm_num only [Nat.cast_ofNat]; exact hu)
    have hbound : q ≤ s*s :=
      prefix_bound D hpos hit s q hs ((le_max_right _ _).trans hstart)
    exact (first s hs).mpr ⟨q,(mem_Ioc.mp (mem_filter.mp hq).1).1,hbound,hstart,hend⟩
  have hcoarse := coarse_bound n p u C low
  have hfine := fine_bound n 65536 (by decide) A p u W (fun _ h => (mem_filter.mp h).2)
    (separation t) high
  exact budget n _ _ _ _ hn hdy hgrid hcoarse hfine

private lemma integer_mesh (n : ℕ) (hn : 50000 ≤ n) (j : ℕ)
    (hj : 65536*(n/2) ≤ j) :
    let s := (Nat.sqrt^[16]) (2^j)
    0 < s ∧ (↑(65536:ℕ):ℝ) * logb 2 s ≤ j ∧ (j:ℝ) ≤ (↑(65536:ℕ):ℝ) * logb 2 s + 1 := by
  have hl : 2*65536 ≤ 2^(n/2) :=
    le_trans (show 2*65536 ≤ (2:ℕ)^17 by decide) (Nat.pow_le_pow_right (by decide) (by omega))
  exact mesh_sqrt 16 j (n/2) hl hj

-- The positivity argument and the use of the simultaneous approximation
-- theorem follow distance_facts in the same reduction by @MonMothma1ABY.
private lemma root_positive :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  (D 0 = 0) ∧ (∀ q, 0 < q → 0 < D q) := by
  intro a b r D
  constructor
  · norm_num [D,r,Int.floor_eq_iff]
  · intro q hq
    have ha : Irrational a := by
      dsimp only [a]
      rw [one_div]
      exact (irrational_sqrt_two).inv
    exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr
      ((ha.natCast_mul hq.ne').ne_int ⌊q*a+1/2⌋))) (le_max_left _ _)

private lemma visit_exists :
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  ∀ s : ℕ, 0 < s → ∃ q ∈ Ioc 0 (s*s), (s:ℝ) * D q < 1 := by
  intro a b r D s hs
  obtain ⟨q,hq,hb,⟨z,hz⟩,⟨v,hv⟩⟩ := OMA.R_oeis_a346308_R2_H3_R1.joint a b s hs
  refine ⟨q,mem_Ioc.mpr ⟨hq,hb⟩,(lt_div_iff₀' (by positivity : 0 < (s:ℝ))).mp ?_⟩
  exact max_lt ((round_nearest (q*a) z).trans_lt hz) ((round_nearest (q*b) v).trans_lt hv)

-- Keep the frequency bounds independent of which decision procedure Lean
-- chooses when the concrete arithmetic predicate replaces C.
private lemma count_lower {s : Finset ℕ} {P : ℕ → Prop} {d e : DecidablePred P}
    {x : ℕ} (h : x ≤ 1000 * #(@Finset.filter ℕ P d s)) :
    x ≤ 1000 * #(@Finset.filter ℕ P e s) := by
  rw [Subsingleton.elim e d]
  exact h

private lemma count_upper {s : Finset ℕ} {P : ℕ → Prop} {d e : DecidablePred P}
    {x : ℕ} (h : 10000 * #(@Finset.filter ℕ P d s) ≤ x) :
    10000 * #(@Finset.filter ℕ P e s) ≤ x := by
  rw [Subsingleton.elim e d]
  exact h

/-- A lower frequency bound for the middle three bins at the first hit of each dyadic box. -/
def H1 : Prop :=
  let V := fun s q : ℕ =>
    let M := 5*s
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  let C := fun s : ℕ => ∃ q ∈ Ioc 0 (s*s),
    1 ≤ V s q ∧ V s q < 4 ∧ ∀ i ∈ Ioo 0 q, 5 ≤ V s i
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    309*n ≤ 1000 * #((Ico (n/2) n).filter (fun k => C (2^k)))

/-- An upper frequency bound for the middle three bins on the integer root scale. -/
def H2 : Prop :=
  let V := fun s q : ℕ =>
    let M := 5*s
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  let C := fun s : ℕ => ∃ q ∈ Ioc 0 (s*s),
    1 ≤ V s q ∧ V s q < 4 ∧ ∀ i ∈ Ioo 0 q, 5 ≤ V s i
  ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    10000 * #((Ico (65536*(n/2)) (65536*n)).filter (fun j => C ((Nat.sqrt^[16]) (2^j)))) ≤
      3113 * (65536*n)

theorem main : H1 → H2 → OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hd hf
  obtain ⟨b₁,h₁⟩ := hd
  obtain ⟨b₂,h₂⟩ := hf
  refine ⟨50000+b₁+b₂,?_⟩
  intro n hn
  let a : ℝ := 1/√2
  let b : ℝ := 1/√3
  let r := fun (s : ℝ) (q : ℕ) => q*s - ⌊q*s+1/2⌋
  let D := fun q => max |r a q| |r b q|
  let V := fun s q : ℕ =>
    let M := 5*s
    let e := fun d : ℕ =>
      let r := Nat.sqrt ((M*q)^2 / d) % M
      min r (M-1-r)
    max (e 2) (e 3)
  let C := fun s : ℕ => ∃ q ∈ Ioc 0 (s*s),
    1 ≤ V s q ∧ V s q < 4 ∧ ∀ i ∈ Ioo 0 q, 5 ≤ V s i
  have hn' : 50000 ≤ n := by omega
  exact compare_grids D C (fun j => (Nat.sqrt^[16]) (2^j)) root_positive.2 visit_exists n hn'
    (first_iff D V root_positive.1 root_positive.2 joint_bin) (integer_mesh n hn')
    (count_lower (h₁ n (by omega))) (count_upper (h₂ n (by omega)))

end OMA.R_oeis_a346308_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
