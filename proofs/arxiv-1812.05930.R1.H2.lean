import OMAReductions.R_arxiv_1812_05930_R1

/- Private integration for GearoidDC with Codex. IM backbone, structural lemmas and global
   exchange from im-lean-1812. IMCorrection contact and excess lemmas from Phase 7.
   HuFive and HuBridge from induced-matching-hu. Noncycle witnesses from transfer
   existential/integration. Endpoint argument after independent transfer work,
   with the private matching method credited to @chillout222, the structural
   argument of Chung, Gyárfás, Tuza and Trotter, and @ryansolves' R1 definitions. -/

-- Private source: imReplay
-- Credit: @GearoidDC


/- Credit: @GearoidDC with Codex, Endpoint and transfer phase 5.
   Tangent and boundary from Finite.lean. Price generalizes Audit1812.price
   and WeightedRebate.price to a nonunit sum. -/
namespace IM
noncomputable section
lemma tangent {x a b c : ℝ} (hx : 0 < x) (hc : 0 < c) (hab : b*b ≤ 4*a*c) :
    b - c*x ≤ a/x := by
  apply (le_div_iff₀ hx).mpr
  apply (mul_le_mul_iff_right₀ hc).mp
  nlinarith only [sq_nonneg (2*c*x-b),hab]

lemma boundary {h d a b t r : ℝ} (hh : 0 < h) (hd : 0 < d)
    (ht : 0 < t) (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hs : h+d ≤ t+r) (hl : d ≤ r) (hm : a/(t*t) ≤ b/(r*r)) :
    a/t+b/r ≤ a/h+b/d := by
  have u := tangent (a:=a) (b:=2*a/t) (c:=a/(t*t)) hh
    (by positivity) (by field_simp; linarith)
  have v := tangent (a:=b) (b:=2*b/r) (c:=b/(r*r)) hd
    (by positivity) (by field_simp; linarith)
  have u' : a/(t*t)*t = a/t := by field_simp
  have v' : b/(r*r)*r = b/r := by field_simp
  rw [mul_div_assoc] at u v
  linarith only [u,v,u',v',mul_le_mul_of_nonneg_left hs
    (show 0 ≤ a/(t*t) by positivity),mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hl)]


lemma price {h l t a b d : ℝ} (hp : 0 < h) (lp : 0 < l) (budget : h+l ≤ t)
    (ap : 0 < a) (bp : 0 < b) (tp : 0 < t) (disc : (d*t-a-b)^2 ≤ 4*a*b) :
    d ≤ a*(1/h) + b*(1/l) := by
  have P : 0 ≤ a*l^2+b*h^2-(d*t-a-b)*h*l := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by linarith)
    nlinarith only [sq_nonneg (2*a*l-(d*t-a-b)*h),
      mul_le_mul_of_nonneg_right disc (sq_nonneg h)]
  have U := mul_le_mul_of_nonneg_right budget
    (add_nonneg (mul_nonneg ap.le lp.le) (mul_nonneg bp.le hp.le))

  field_simp
  apply (mul_le_mul_iff_right₀ tp).mp
  nlinarith only [P,U]

def stay (u v : ℝ) := min 1 (max 0 ((5/4-max u v)*(8/3)))
def extra (v : ℝ) := max 0 (1-4*v)
def rate (h l : ℝ) := if h+l ≤ 1.003 then min 2 (1.25*(1/h))
  else min 2 (0.625*(1/h+1/l))
def boost (h l : ℝ) := if h+l ≤ 1.003 ∧ 0.50075 < h then 1.25*(1/l) else 0
def third (h l : ℝ) := if 0.82 ≤ h ∧ 0.475 ≤ l then 1.25*(1/l)
  else if 0.19 < l then rate h l else 0

def rows (h l u v : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ 1.25 ≤ u+1.5*v ∧ 1.25 ≤ v+1.5*u ∧
  (1.003 < h+l → 1.25 ≤ u+v ∧ 0.625 ≤ v) ∧
  (h+l ≤ 1.003 → 1 < h+l → h ≤ 0.53 → 2 ≤ u*(1/h)+v*(1/l))

lemma blend {X Y u v : ℝ} (ord : X ≤ Y) (xp : 0 ≤ X)
    (a : 1.25 ≤ u+1.5*v) (b : 1.25 ≤ v+1.5*u)
    {r : ℝ} (lo : r ≤ v) (_hi : r ≤ 0.5) :
    min (0.5*X+0.5*Y) ((1.25-1.5*r)*X+r*Y) ≤ u*X+v*Y := by
  by_cases hv : 0.5 ≤ v
  · apply min_le_of_left_le
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr ord),
      mul_le_mul_of_nonneg_right (show 1 ≤ u+v by linarith) xp]
  rcases le_total Y (1.5*X) with g|g
  · apply min_le_of_left_le
    linarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hv)) (sub_nonneg.mpr g),
      mul_le_mul_of_nonneg_right a xp]
  · apply min_le_of_right_le
    linarith only [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr g),
      mul_le_mul_of_nonneg_right a xp]

lemma row_rate {h l u v : ℝ} (lp : 0 < l) (ord : l ≤ h) (r : rows h l u v) :
    rate h l ≤ u*(1/h)+v*(1/l) := by
  have hp := lp.trans_le ord
  have xy := div_le_div_of_nonneg_left zero_le_one lp ord
  have xp : 0 ≤ 1/h := by positivity
  obtain ⟨_,vn,a,b,c,d⟩ := r
  unfold rate
  split
  · rename_i s
    by_cases z : 1 < h+l ∧ h ≤ 0.53
    · exact min_le_of_left_le (d s z.1 z.2)
    have half : 2 ≤ 0.5*(1/h)+0.5*(1/l) := by
      by_cases t : h+l ≤ 1
      · exact price hp lp t (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have f := boundary (a:=1) (b:=1) (t:=0.53) (r:=0.473) hp lp (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) (by by_contra g; exact z ⟨by linarith, by linarith⟩) (by norm_num)
      linarith only [f]
    have w := blend xy xp a b vn (by norm_num)
    rw [min_le_iff] at w
    rcases w with w|w
    · exact min_le_of_left_le (half.trans w)
    · apply min_le_of_right_le
      linarith only [w]
  · rename_i s
    obtain ⟨j,k⟩ := c (lt_of_not_ge s)
    apply min_le_of_right_le
    linarith only [mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr xy),
      mul_le_mul_of_nonneg_right j xp]

end
end IM


namespace IM
noncomputable section

/- A single interpolation for both price orders. The shorter interval is
   adapted from SharpTransfer.interpolate and the phase 6 conclusion. -/
lemma segment {X Y u v d e b : ℝ} (xp : 0 ≤ X) (yp : 0 ≤ Y) (bp : 0 ≤ b)
    (vn : 0 ≤ v) (un : 0 ≤ u) (a : 1.25 ≤ u+1.5*v) (c : 1.25 ≤ v+1.5*u)
    (small : max u v ≤ 0.875 → 2.48 ≤ u*X+v*Y+0.15*d+0.09*e)
    (left : 2.48 ≤ 0.875*X+0.25*Y+0.15*d+0.09*e)
    (right : 2.48 ≤ 1.25*X+0.15*b+0.09*e)
    (other : 2.48 ≤ 1.25*Y+0.09*e)
    (xy : X ≤ Y) (bb : b ≤ 1.25*Y) :
    2.48 ≤ u*X+v*Y + 0.15*(stay u v*d + extra v*b)+0.09*e := by
  have eb := mul_nonneg (show 0 ≤ extra v from le_max_left ..) bp
  by_cases sm : max u v ≤ 0.875
  · have eq : stay u v = 1 := min_eq_left (le_max_of_le_right (by linarith))
    rw [eq]
    linarith only [small sm,eb]
  let t := stay u v
  have t0 : 0 ≤ t := le_min zero_le_one (le_max_left ..)
  have t1 : t ≤ 1 := min_le_left .. 
  have hi : 1.25-0.375*t ≤ max u v := by
    have eq : t = max 0 ((5/4-max u v)*(8/3)) := min_eq_right
      (max_le (by norm_num) (by linarith))
    rw [eq]
    linarith only [le_max_right (0:ℝ) ((5/4-max u v)*(8/3))]
  have lo : t ≤ 4*v ∧ t ≤ 4*u := by
    have z : (5/4-max u v)*(8/3) ≤ 4*v ∧ (5/4-max u v)*(8/3) ≤ 4*u := by
      constructor <;> linarith [le_max_left u v,le_max_right u v]
    exact ⟨min_le_of_right_le (max_le (by linarith) z.1),
      min_le_of_right_le (max_le (by linarith) z.2)⟩
  have p := mul_le_mul_of_nonneg_left left t0
  rcases le_total v u with m|m
  · rw [max_eq_left m] at hi
    have pay : (0.25*t)*Y + 0.15*(1-t)*b ≤ v*Y + 0.15*extra v*b := by
      have g := mul_le_mul_of_nonneg_left bb (sub_nonneg.mpr lo.1)
      have j := mul_le_mul_of_nonneg_right
        (show 1-4*v ≤ extra v from le_max_right ..) bp
      linarith only [g,j,mul_nonneg (sub_nonneg.mpr lo.1) yp]
    linarith only [p,pay,mul_le_mul_of_nonneg_right hi xp,
      mul_le_mul_of_nonneg_left right (sub_nonneg.mpr t1)]
  · rw [max_eq_right m] at hi
    linarith only [p,eb,mul_le_mul_of_nonneg_right hi yp,
      mul_le_mul_of_nonneg_right lo.2 xp, mul_le_mul_of_nonneg_left xy t0,
      mul_le_mul_of_nonneg_left other (sub_nonneg.mpr t1)]

end
end IM

namespace IM
noncomputable section

lemma large {h l u v : ℝ} (lp : 0 < l) (ord : l ≤ h) (hh : h ≤ 1)
    (low : l ≤ 0.50075) (hs : h+l ≤ 11/8) (big : 1.003 < h+l)
    (r : rows h l u v) :
    2.48 ≤ u*(1/h)+v*(1/l) + 0.15*(stay u v * rate h l + extra v * boost h l)
      + 0.09*third h l := by
  have hp := lp.trans_le ord
  have X : 1 ≤ 1/h := (le_div_iff₀ hp).mpr (by linarith)
  have Y : 1.997 ≤ 1/l := (le_div_iff₀ lp).mpr (by linarith)
  obtain ⟨un,vn,_,_,f,_⟩ := r
  obtain ⟨uv,vf⟩ := f big
  have R : 0.625*(1/h+1/l) ≤ u*(1/h)+v*(1/l) := by
    linarith only [mul_nonneg (sub_nonneg.mpr vf)
      (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_one lp ord)),
      mul_le_mul_of_nonneg_right uv (show 0 ≤ 1/h by positivity)]
  have bd := boundary (a:=1) (b:=1) (t:=0.87425) hp lp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) low (by norm_num)
  have D : 1.963 ≤ rate h l := by
    rw [rate,if_neg (not_le.mpr big)]
    exact le_min (by norm_num) (by linarith only [bd])
  have st : 0 ≤ stay u v := le_min zero_le_one (le_max_left ..)
  have ex : boost h l = 0 := if_neg (fun g => (not_le.mpr big) g.1)
  rw [ex,mul_zero,add_zero]
  by_cases tiny : l ≤ 0.19
  · have tt : third h l = 0 := by
      rw [third,if_neg (by rintro ⟨_,a⟩; linarith),if_neg (by linarith)]
    have y : 5 ≤ 1/l := (le_div_iff₀ lp).mpr (by linarith)
    rw [tt]
    linarith only [R,y,X,mul_le_mul_of_nonneg_left D st,st]
  have E : 1.963 ≤ third h l := by
    unfold third
    split
    · linarith
    · rw [if_pos (lt_of_not_ge tiny)]
      exact D
  by_cases m : max u v ≤ 0.875
  · have eq : stay u v = 1 := min_eq_left (le_max_of_le_right (by linarith))
    rw [eq]
    by_cases k : 0.82 ≤ h ∧ 0.475 ≤ l
    · rw [third,if_pos k]
      linarith only [R,bd,D,Y]
    have p : 2 ≤ 0.625*(1/h+1/l) := by
      by_cases a : h < 0.82
      · have z : 1.21 ≤ 1/h := (le_div_iff₀ hp).mpr (by linarith)
        linarith
      have j : l ≤ 0.475 := le_of_not_gt fun t => k ⟨le_of_not_gt a,t.le⟩
      have g := boundary (a:=1) (b:=1) (t:=0.9) hp lp (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) j (by norm_num)
      linarith only [g]
    have eqd : rate h l = 2 := by rw [rate,if_neg (not_le.mpr big),min_eq_left p]
    rw [third,if_neg k,if_pos (lt_of_not_ge tiny),eqd]
    linarith only [p,R]
  have bound : 1.25-0.375*stay u v ≤ max u v := by
    rw [stay,min_eq_right (max_le (by norm_num) (by linarith))]
    linarith only [le_max_right (0:ℝ) ((5/4-max u v)*(8/3))]
  have st1 : stay u v ≤ 1 := min_le_left ..
  have pay := mul_le_mul_of_nonneg_left D st
  have x := mul_le_mul_of_nonneg_left X un
  have y := mul_le_mul_of_nonneg_left Y vn
  rcases le_total u v with a|a
  · rw [max_eq_right a] at bound
    linarith only [x,y,uv,st1,bound,pay,E]
  · rw [max_eq_left a] at bound
    linarith only [x,y,vf,st1,bound,pay,E]

end
end IM

namespace IM
noncomputable section

lemma ordinaryCorners {h l : ℝ} (lp : 0 < l) (ord : l ≤ h) (hh : h ≤ 1)
    (low : l ≤ 0.50075) (hs : h+l ≤ 1.003) :
    (2.48 ≤ 0.875*(1/h)+0.25*(1/l)+0.15*rate h l+0.09*third h l) ∧
    (2.48 ≤ 1.25*(1/h)+0.15*boost h l+0.09*third h l) ∧
    (2.48 ≤ 1.25*(1/l)+0.09*third h l) ∧
    ((rate h l = 2 ∧ third h l = 2) ∨
      2.48 ≤ 0.5*(1/h)+0.5*(1/l)+0.15*rate h l+0.09*third h l) := by
  have hp := lp.trans_le ord
  have X : 1 ≤ 1/h := (le_div_iff₀ hp).mpr (by linarith)
  have Y : 1.997 ≤ 1/l := (le_div_iff₀ lp).mpr (by linarith)
  have bk : 2.48 ≤ 1.25*(1/h) + 0.15*boost h l + 0.09*third h l := by
    rw [boost]
    split
    · by_cases tiny : l ≤ 0.19
      · have j := boundary (a:=1.25) (b:=0.1875) (t:=0.813) hp lp (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by linarith) tiny (by norm_num)
        rw [third,if_neg (by rintro ⟨_,k⟩; linarith),if_neg (by linarith)]
        simp only [div_eq_mul_inv] at j ⊢
        linarith only [j]
      rw [third,if_neg (by rintro ⟨a,b⟩; linarith),if_pos (lt_of_not_ge tiny),rate,if_pos hs]
      rcases le_total (2:ℝ) (1.25*(1/h)) with g|g
      · rw [min_eq_left g]
        have j := price (a:=1.25) (b:=0.1875) (d:=2.30) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
      · rw [min_eq_right g]
        have j := price (a:=1.3625) (b:=0.1875) (d:=2.48) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
    · rename_i k
      have g : h ≤ 0.50075 := le_of_not_gt (fun z => k ⟨hs,z⟩)
      have j : 1.997 ≤ 1/h := (le_div_iff₀ hp).mpr (by linarith)
      rw [third,if_neg (by rintro ⟨a,b⟩; linarith),rate,if_pos hs,min_eq_left (by linarith)]
      split <;> linarith
  refine ⟨?_,bk,?_,?_⟩
  · rw [third,if_neg (by rintro ⟨a,b⟩; linarith),rate,if_pos hs]
    split
    · rcases le_total (2:ℝ) (1.25*(1/h)) with g|g
      · rw [min_eq_left g]
        have j := price (a:=0.875) (b:=0.25) (d:=2) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
      · rw [min_eq_right g]
        have j := price (a:=1.175) (b:=0.25) (d:=2.48) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
    · rename_i k
      have j := boundary (a:=0.875) (b:=0.25) (t:=0.813) hp lp (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by linarith) (le_of_not_gt k) (by norm_num)
      have d : 1.25 ≤ min 2 (1.25*(1/h)) := le_min (by norm_num) (by linarith)
      simp only [div_eq_mul_inv] at j d ⊢
      linarith only [j,d]
  · rw [third,if_neg (by rintro ⟨a,b⟩; linarith),rate,if_pos hs]
    have d : 1.25 ≤ min 2 (1.25*(1/h)) := le_min (by norm_num) (by linarith)
    split <;> linarith
  · rw [third,if_neg (by rintro ⟨a,b⟩; linarith),rate,if_pos hs]
    split
    · rcases le_total (2:ℝ) (1.25*(1/h)) with g|g
      · rw [min_eq_left g]
        exact .inl ⟨rfl,rfl⟩
      · rw [min_eq_right g]
        right
        have j := price (a:=0.8) (b:=0.5) (d:=2.48) hp lp hs
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith only [j]
    · rename_i k
      right
      have y : 5 ≤ 1/l := (le_div_iff₀ lp).mpr (by linarith)
      have d : 1.25 ≤ min 2 (1.25*(1/h)) := le_min (by norm_num) (by linarith)
      linarith

theorem pointwise {h l u v : ℝ} (lp : 0 < l) (ord : l ≤ h) (hh : h ≤ 1)
    (low : l ≤ 0.50075) (hs : h+l ≤ 11/8) (r : rows h l u v) :
    2.48 ≤ u*(1/h)+v*(1/l) + 0.15*(stay u v * rate h l + extra v * boost h l)
      + 0.09*third h l := by
  rcases le_or_gt (h+l) 1.003 with s|s
  · have hp := lp.trans_le ord
    have xy := div_le_div_of_nonneg_left zero_le_one lp ord
    have xp : 0 ≤ 1/h := by positivity
    have yp : 0 ≤ 1/l := by positivity
    have b : 0 ≤ boost h l ∧ boost h l ≤ 1.25*(1/l) := by
      unfold boost
      split <;> constructor <;> linarith
    obtain ⟨p,q,w,g⟩ := ordinaryCorners lp ord hh low s
    have rr := row_rate lp ord r
    obtain ⟨un,vn,a,c,_,_⟩ := r
    refine segment xp yp b.1 vn un a c ?_ p q w xy b.2
    intro sm
    rcases g with ⟨d,e⟩|f
    · linarith only [d,e,rr]
    have lo : 0.25 ≤ v := by linarith [le_max_left u v]
    have z := blend xy xp a c lo (by norm_num)
    rw [min_le_iff] at z
    rcases z with z|z <;> linarith only [p,f,z]
  · exact large lp ord hh low hs s r

end
end IM


/- Credit: @GearoidDC. Weighted summation adapted from phase 5 Threshold
   and phase 2 Charge. Exact finite interpolation at all breakpoints. -/
namespace IM
open Finset
noncomputable section

lemma piecewise (P : Finset ℝ) (F : ℝ → ℝ)
    (step : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ x ∈ P, ¬ (a < x ∧ x < b)) → F b ≤ F a) :
    F 1 ≤ F 0 := by
  classical
  suffices ∀ S : Finset ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
      (∀ x ∈ P, a < x → x < b → x ∈ S) → F b ≤ F a from
    this P 0 1 le_rfl zero_lt_one le_rfl (fun _ hx _ _ => hx)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a b ha hab hb sub
    by_cases ok : ∀ x ∈ P, ¬ (a < x ∧ x < b)
    · exact step a b ha hab hb ok
    push Not at ok
    obtain ⟨x,hx,ax,xb⟩ := ok
    have smaller := ih (S.erase x) (erase_ssubset (sub x hx ax xb))
    apply le_trans (b := F x)
    · exact smaller x b (ha.trans ax.le) xb hb fun y hy xy yb =>
        mem_erase.mpr ⟨xy.ne',sub y hy (ax.trans xy) yb⟩
    · exact smaller a x ha ax (xb.le.trans hb) fun y hy ay yx =>
        mem_erase.mpr ⟨yx.ne,sub y hy ay (yx.trans xb)⟩

lemma sweep {ι : Type} (S : Finset ι) (s t A B : ι → ℝ) (Q : ℝ)
    (valid : ∀ i ∈ S, 0 ≤ s i ∧ s i ≤ 1 ∧ 0 ≤ t i)
    (bill : ∀ z : ℝ, 0 < z → z < 1 →
      (∑ i ∈ S, ((if z < s i then A i else 0) + (if t i < z then B i else 0))) ≤ Q) :
    (∑ i ∈ S, (s i*A i+max 0 (1-t i)*B i)) ≤ Q := by
  classical
  let F (z : ℝ) := (∑ i ∈ S, (min z (s i)*A i+max 0 (z-t i)*B i))-z*Q
  have cmp : F 1 ≤ F 0 := by
    apply piecewise (S.image s ∪ S.image t)
    intro a b ha ab hb clear
    let z := (a+b)/2
    have az : a < z := by unfold z; linarith
    have zb : z < b := by unfold z; linarith
    have h := mul_le_mul_of_nonneg_left (bill z (ha.trans_lt az) (zb.trans_le hb))
      (sub_nonneg.mpr ab.le)
    rw [mul_sum] at h
    have eq : (∑ i ∈ S, (min b (s i)*A i+max 0 (b-t i)*B i)) -
        (∑ i ∈ S, (min a (s i)*A i+max 0 (a-t i)*B i)) =
        ∑ i ∈ S, (b-a)*((if z < s i then A i else 0)+(if t i < z then B i else 0)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      have g := clear _ (mem_union_left _ (mem_image_of_mem s hi))
      have j := clear _ (mem_union_right _ (mem_image_of_mem t hi))
      have ds : min b (s i)-min a (s i) = if z < s i then b-a else 0 := by
        by_cases k : s i ≤ a
        · rw [min_eq_right (k.trans ab.le),min_eq_right k,if_neg (by linarith),sub_self]
        · have u : b ≤ s i := le_of_not_gt fun w => g ⟨lt_of_not_ge k,w⟩
          rw [min_eq_left u,min_eq_left (ab.le.trans u),if_pos (by linarith)]
      have dt : max 0 (b-t i)-max 0 (a-t i) = if t i < z then b-a else 0 := by
        by_cases k : t i ≤ a
        · rw [max_eq_right (by linarith : 0 ≤ b-t i),max_eq_right (sub_nonneg.mpr k),
            if_pos (by linarith)]
          ring
        · have u : b ≤ t i := le_of_not_gt fun w => j ⟨lt_of_not_ge k,w⟩
          rw [max_eq_left (sub_nonpos.mpr u),max_eq_left (by linarith : a-t i ≤ 0),
            if_neg (by linarith),sub_self]
      have m := congrArg (· * A i) ds
      have n := congrArg (· * B i) dt
      simp only [ite_mul,zero_mul] at m n
      simp only [mul_add,mul_ite,mul_zero]
      linarith only [m,n]
    unfold F
    linarith only [h,eq]
  have one : F 1 = (∑ i ∈ S, (s i*A i+max 0 (1-t i)*B i))-Q := by
    unfold F
    rw [one_mul]
    congr 1
    exact sum_congr rfl fun i hi => by rw [min_eq_right (valid i hi).2.1]
  have zero : F 0 = 0 := by
    unfold F
    rw [zero_mul,sub_zero]
    exact sum_eq_zero fun i hi => by
      rw [min_eq_left (valid i hi).1,max_eq_left (sub_nonpos.mpr (valid i hi).2.2)]
      ring
  rw [one,zero] at cmp
  exact sub_nonpos.mp cmp

end
end IM


namespace IM
open Finset
noncomputable section

def bill (h l u v z : ℝ) :=
  (if z < stay u v then rate h l else 0) +
  (if 4*v < z then boost h l else 0)

/- The normalized threshold is four times the low-price cutoff. -/
theorem weighted {ι : Type} (S : Finset ι) (x h l u v : ι → ℝ) (Q K : ℝ)
    (valid : ∀ i ∈ S, 0 ≤ x i ∧ 0 < l i ∧ l i ≤ h i ∧ h i ≤ 1 ∧
        l i ≤ 0.50075 ∧ h i+l i ≤ 11/8 ∧ rows (h i) (l i) (u i) (v i))
    (base : (∑ i ∈ S, x i*(u i*(1/h i)+v i*(1/l i))) ≤ Q)
    (steps : ∀ z : ℝ, 0 < z → z < 1 →
      (∑ i ∈ S, x i*bill (h i) (l i) (u i) (v i) z) ≤ Q)
    (extreme : (∑ i ∈ S, x i*third (h i) (l i)) ≤ Q+500*K) :
    2.48*(∑ i ∈ S, x i) ≤ 1.24*Q+45*K := by
  have avg := sweep S (fun i => stay (u i) (v i)) (fun i => 4*v i)
    (fun i => x i*rate (h i) (l i)) (fun i => x i*boost (h i) (l i)) Q
    (by
      intro i hi
      obtain ⟨_,_,_,_,_,_,_,vn,_⟩ := valid i hi
      exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..,by linarith⟩)
    (by
      intro z hz h
      simpa only [bill,mul_add,mul_ite,mul_zero] using steps z hz h)
  have f : 2.48*(∑ i ∈ S, x i) ≤
      (∑ i ∈ S, x i*(u i*(1/h i)+v i*(1/l i))) +
      0.15*(∑ i ∈ S, (stay (u i) (v i)*(x i*rate (h i) (l i))+
        max 0 (1-4*v i)*(x i*boost (h i) (l i)))) +
      0.09*(∑ i ∈ S, x i*third (h i) (l i)) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨xn,lp,o,hp,lo,s,r⟩ := valid i hi
    have j := mul_le_mul_of_nonneg_left (pointwise lp o hp lo s r) xn
    unfold extra at j
    linarith only [j]
  linarith only [f,base,avg,extreme]

lemma restore {D K X Y : ℝ} (k : 0 ≤ K) (trim : X ≤ Y+1334*K)
    (bound : 2.48*Y ≤ 1.24*((1.25*D+418000)*K)+45*K) :
    X ≤ (5/8*D+211000)*K := by linarith only [k,trim,bound]

end
end IM

/- Credit: @GearoidDC. Endpoint tests from @ryansolves. Incidence identity
   adapted from incident_card_succ and Lift.lean. Extremal matching method
   from @chillout222's regular case. -/
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

def inside (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  (edges G).filter fun e => e.toFinset ⊆ A

lemma memIn {e : Sym2 (Fin n)} :
    e ∈ inside G A ↔ e ∈ edges G ∧ ∀ i ∈ e, i ∈ A := by
  simp [inside,Finset.subset_iff]

lemma pairIn : s(a,b) ∈ inside G A ↔ G.Adj a b ∧ a ∈ A ∧ b ∈ A := by
  simp [memIn,edges,Sym2.mem_iff]

lemma monoIn (h : A ⊆ B) : inside G A ⊆ inside G B := by
  intro e he
  exact memIn.mpr ⟨(memIn.mp he).1,fun i hi => h ((memIn.mp he).2 i hi)⟩

def star (E : Finset (Sym2 (Fin n))) (x : Sym2 (Fin n) → ℝ) (i : Fin n) :=
  ∑ e ∈ E with i ∈ e, x e

lemma starRow (hx : feasible G x) (h : G.Adj a b) :
    star (inside G A) x a + star (inside G A) x b ≤ 1 + x s(a,b) := by
  classical
  have he : s(a,b) ∈ edges G := by simpa [edges] using h
  have row : incidentBlock G s(a,b) = ((edges G).filter fun e => a ∈ e) ∪
      ((edges G).filter fun e => b ∈ e) := by
    ext f
    simp only [incidentBlock,mem_filter,← nonempty_iff_ne_empty,Finset.Nonempty,
      mem_inter,Sym2.mem_toFinset,Sym2.mem_iff,mem_union]
    grind
  have common : ((edges G).filter fun e => a ∈ e) ∩
      ((edges G).filter fun e => b ∈ e) = {s(a,b)} := by
    ext f
    simp only [mem_inter,mem_filter,mem_singleton]
    constructor
    · exact fun g => (Sym2.mem_and_mem_iff h.ne).mp ⟨g.1.2,g.2.2⟩
    · rintro rfl
      exact ⟨⟨he,Sym2.mem_mk_left ..⟩,⟨he,Sym2.mem_mk_right ..⟩⟩
  have sub (i : Fin n) : star (inside G A) x i ≤ star (edges G) x i :=
    sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset ..))
      (fun e he _ => hx.1 e (mem_filter.mp he).1)
  apply (add_le_add (sub a) (sub b)).trans
  unfold star
  rw [← sum_union_inter,← row,common,sum_singleton]
  exact add_le_add_left (hx.2 _ he) _

lemma starOne (hx : feasible G x) (a : Fin n) : star (inside G A) x a ≤ 1 := by
  unfold star
  by_cases h : ((inside G A).filter fun e => a ∈ e).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    apply le_trans _ (hx.2 _ (memIn.mp ha).1)
    apply sum_le_sum_of_subset_of_nonneg _ (fun f hf _ => hx.1 f (mem_filter.mp hf).1)
    intro f hf
    exact mem_filter.mpr ⟨(memIn.mp (mem_filter.mp hf).1).1,nonempty_iff_ne_empty.mp
      ⟨a,mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hb,Sym2.mem_toFinset.mpr (mem_filter.mp hf).2⟩⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    norm_num

lemma atCenter (hx : feasible G x) (a : Fin n)
    (all : ∀ b ∈ B, G.Adj a b) : (∑ b ∈ B, x s(a,b)) ≤ 1 := by
  have sub : B.image (fun b => s(a,b)) ⊆ (inside G univ).filter fun e => a ∈ e := by
    intro e he
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨pairIn.mpr ⟨all b hb,mem_univ _,mem_univ _⟩,Sym2.mem_mk_left ..⟩
  rw [← sum_image (f:=x) (g:=fun b => s(a,b)) (by
    intro i _ j _ eq
    simp only [Sym2.eq_iff] at eq
    grind)]
  exact (sum_le_sum_of_subset_of_nonneg sub
    (fun e he _ => hx.1 e (memIn.mp (mem_filter.mp he).1).1)).trans
      (starOne (A:=univ) hx a)

lemma loss (hx : feasible G x) (A B : Finset (Fin n)) :
    (∑ e ∈ inside G A, x e) ≤ (∑ e ∈ inside G (A \ B), x e) +
      ∑ i ∈ B, star (inside G A) x i := by
  classical
  have eq : inside G (A \ B) = (inside G A).filter (fun e => ∀ i ∈ e, i ∉ B) := by
    ext e
    simp only [mem_filter,memIn,mem_sdiff]
    grind
  rw [eq,sum_filter]
  unfold star
  simp_rw [sum_filter]
  rw [sum_comm (s:=B),← sum_add_distrib]
  apply sum_le_sum
  intro e he
  have nn (i : Fin n) (_ : i ∈ B) : 0 ≤ if i ∈ e then x e else 0 := by
    split
    · exact hx.1 _ (memIn.mp he).1
    · exact le_rfl
  split
  · exact le_add_of_nonneg_right (sum_nonneg nn)
  · rename_i h
    push Not at h
    obtain ⟨i,hi,ib⟩ := h
    have j := single_le_sum nn ib
    simpa [hi] using j

def Best (G : SimpleGraph (Fin n)) (E M : Finset (Sym2 (Fin n))) : Prop :=
  M ⊆ E ∧ inducedMatching G M ∧ ∀ N, N ⊆ E → inducedMatching G N → N.card ≤ M.card

lemma best (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n))) : ∃ M, Best G E M := by
  classical
  let S := E.powerset.filter (inducedMatching G)
  have emp : ∅ ∈ S := by simp [S,inducedMatching]
  obtain ⟨M,hm,hmax⟩ := S.exists_max_image Finset.card ⟨_,emp⟩
  exact ⟨M,mem_powerset.mp (mem_filter.mp hm).1,(mem_filter.mp hm).2,
    fun N hN h => hmax N (mem_filter.mpr ⟨mem_powerset.mpr hN,h⟩)⟩

end
end IM

namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

lemma freeInsert (hm : inducedMatching G M) (h : G.Adj a b)
    (clear : ∀ f ∈ M, ∀ i ∈ f, ¬ G.Adj a i ∧ ¬ G.Adj b i) :
    inducedMatching G (insert s(a,b) M) ∧ s(a,b) ∉ M := by
  constructor
  · apply induced_iff_endpoints.mpr
    refine ⟨insert_subset (by simpa [edges] using h) hm.1,?_⟩
    intro e he f hf i hi j hj adj
    rcases mem_insert.mp he with rfl|em <;> rcases mem_insert.mp hf with rfl|fm
    · rfl
    · rcases Sym2.mem_iff.mp hi with rfl|rfl
      · exact ((clear f fm j hj).1 adj).elim
      · exact ((clear f fm j hj).2 adj).elim
    · rcases Sym2.mem_iff.mp hj with rfl|rfl
      · exact ((clear e em i hi).1 adj.symm).elim
      · exact ((clear e em i hi).2 adj.symm).elim
    · exact (induced_iff_endpoints.mp hm).2 e em f fm i hi j hj adj
  · exact fun he => (clear _ he b (Sym2.mem_mk_right ..)).1 h

lemma blocks (hm : Best G E M) (h : G.Adj a b) (he : s(a,b) ∈ E) :
    ∃ f ∈ M, ∃ i ∈ f, G.Adj a i ∨ G.Adj b i := by
  by_contra! hno
  obtain ⟨hi,out⟩ := freeInsert hm.2.1 h hno
  have g := hm.2.2 _ (insert_subset he hm.1) hi
  rw [card_insert_of_notMem out] at g
  omega

variable [DecidableRel G.Adj]

lemma neighborPay (hx : feasible G x) (A : Finset (Fin n)) (a : Fin n) :
    (∑ i ∈ G.neighborFinset a, star (inside G A) x i) ≤
      degreeBound G * (1-star (inside G A) x a) + 1 := by
  have sub (i) (hi : i ∈ G.neighborFinset a) := (G.mem_neighborFinset a i).mp hi
  have deg : (G.degree a : ℝ) ≤ degreeBound G := by
    have eq : degreeBound G = G.maxDegree := by unfold degreeBound; congr 1
    rw [eq]
    exact_mod_cast G.degree_le_maxDegree a
  calc
    _ ≤ ∑ i ∈ G.neighborFinset a, ((1-star (inside G A) x a)+x s(a,i)) := by
      exact sum_le_sum fun i hi => by linarith only [starRow (A:=A) hx (sub i hi)]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree]
      exact add_le_add (mul_le_mul_of_nonneg_right deg (sub_nonneg.mpr (starOne hx a)))
        (atCenter hx a sub)

lemma cutPay (hx : feasible G x) (A : Finset (Fin n)) (a b : Fin n)
    (big : 11/8 < star (inside G A) x a + star (inside G A) x b) :
    (∑ e ∈ inside G A, x e) ≤
      (∑ e ∈ inside G (A \ (G.neighborFinset a ∪ G.neighborFinset b)), x e)
        + (5/8 * degreeBound G + 2) := by
  apply (loss hx A _).trans
  apply add_le_add le_rfl
  have tot := sum_union_inter (s₁:=G.neighborFinset a) (s₂:=G.neighborFinset b)
    (f:=star (inside G A) x)
  have nn (i : Fin n) : 0 ≤ star (inside G A) x i :=
    sum_nonneg fun e he => hx.1 _ (memIn.mp (mem_filter.mp he).1).1
  have g : 0 ≤ ∑ i ∈ G.neighborFinset a ∩ G.neighborFinset b, star (inside G A) x i :=
    sum_nonneg fun i _ => nn i
  linarith only [tot,g,neighborPay hx A a,neighborPay hx A b,
    mul_le_mul_of_nonneg_left big.le (Nat.cast_nonneg (α:=ℝ) (degreeBound G))]

end
end IM



namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

def capped (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (x : Sym2 (Fin n) → ℝ) :=
  ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → star (inside G A) x a + star (inside G A) x b ≤ 11/8

def factor (G : SimpleGraph (Fin n)) := 5/8 * (degreeBound G : ℝ) + 211000

variable [DecidableRel G.Adj]

theorem peel (hx : feasible G x)
    (last : ∀ A : Finset (Fin n), capped G A x →
      ∃ M, M ⊆ inside G A ∧ inducedMatching G M ∧ (∑ e ∈ inside G A, x e) ≤ factor G * M.card)
    (A : Finset (Fin n)) :
    ∃ M, M ⊆ inside G A ∧ inducedMatching G M ∧ (∑ e ∈ inside G A, x e) ≤ factor G * M.card := by
  classical
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases cap : capped G A x
    · exact last A cap
    unfold capped at cap
    push Not at cap
    obtain ⟨a,ha,b,hb,ab,big⟩ := cap
    let B := A \ (G.neighborFinset a ∪ G.neighborFinset b)
    have sub : B ⊆ A := sdiff_subset
    have lt : B ⊂ A := by
      refine ⟨sub,fun t => (mem_sdiff.mp (t hb)).2 ?_⟩
      exact mem_union_left _ ((G.mem_neighborFinset a b).mpr ab)
    obtain ⟨N,sN,im,bound⟩ := ih B lt
    have clear : ∀ f ∈ N, ∀ i ∈ f, ¬ G.Adj a i ∧ ¬ G.Adj b i := by
      intro f hf i hi
      have j := (mem_sdiff.mp ((memIn.mp (sN hf)).2 i hi)).2
      simpa using j
    obtain ⟨im',fresh⟩ := freeInsert im ab clear
    refine ⟨insert s(a,b) N,insert_subset (pairIn.mpr ⟨ab,ha,hb⟩) (sN.trans (monoIn sub)),im',?_⟩
    rw [card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one]
    have pay := cutPay hx A a b big
    unfold factor at *
    unfold B at bound
    linarith only [pay,bound]

def CappedBound : Prop := ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Sym2 (Fin n) → ℝ), feasible G x → ∀ A, capped G A x →
      ∃ M, M ⊆ inside G A ∧ inducedMatching G M ∧ (∑ e ∈ inside G A, x e) ≤ factor G * M.card

theorem unrestricted (last : CappedBound) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Sym2 (Fin n) → ℝ) (hx : feasible G x) :
    ∃ M, inducedMatching G M ∧ (∑ e ∈ edges G, x e) ≤ (5/8 * (degreeBound G : ℝ)+211000)*M.card := by
  obtain ⟨M,_,im,h⟩ := peel hx (last G x hx) univ
  have eq : inside G univ = edges G := by ext; simp [memIn]
  rw [eq] at h
  exact ⟨M,im,h⟩

theorem h2_of_capped (last : CappedBound) : OMA.R_arxiv_1812_05930_R1.H2 := by
  refine ⟨211000,by norm_num,?_⟩
  intro n G inst _ _ x hx
  exact unrestricted last G x hx

end
end IM

namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

lemma sparse (hx : feasible G x) {d : ℝ} (a : Fin n) (B : Finset (Fin n))
    (all : ∀ b ∈ B, G.Adj a b ∧ d ≤ x s(a,b)) : B.card * d ≤ (1 : ℝ) := by
  have g : (∑ _b ∈ B, d) ≤ ∑ b ∈ B, x s(a,b) :=
    sum_le_sum fun b hb => (all b hb).2
  rw [sum_const,nsmul_eq_mul] at g
  exact g.trans (atCenter hx a fun b hb => (all b hb).1)

lemma lossCard (hx : feasible G x) (A B : Finset (Fin n)) :
    (∑ e ∈ inside G A, x e) ≤ (∑ e ∈ inside G (A \ B), x e) + B.card := by
  apply (loss hx A B).trans
  apply add_le_add le_rfl
  simpa using sum_le_sum (s:=B) (fun i _ => starOne (A:=A) hx i)

def separated (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (L : Fin n → ℝ) :=
  ∀ a ∈ F, ∀ b ∈ F, G.Adj a b → L a ≤ 0.50075 ∨ L b ≤ 0.50075

def Residual : Prop := ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Sym2 (Fin n) → ℝ), feasible G x → ∀ A F, F ⊆ A → capped G A x →
    separated G F (star (inside G A) x) → ∀ M, Best G (inside G F) M →
      2.48*(∑ e ∈ inside G F, x e) ≤
        1.24*((1.25*(degreeBound G : ℝ)+418000)*M.card)+45*M.card

theorem omitHigh (last : Residual) : CappedBound := by
  classical
  intro n G inst x hx A cap
  let L := star (inside G A) x
  let H := A.filter fun i => 0.50075 < L i
  let N := fun i => H.filter fun j => G.Adj i j
  have few (i) (hi : i ∈ H) : (N i).card ≤ 667 := by
    have g : (N i).card * (0.0015:ℝ) ≤ 1 := by
      apply sparse hx i
      intro j hj
      obtain ⟨jh,ij⟩ := mem_filter.mp hj
      refine ⟨ij,?_⟩
      have z := starRow (A:=A) hx ij
      change L i + L j ≤ _ at z
      linarith only [z,(mem_filter.mp hi).2,(mem_filter.mp jh).2]
    have w : ((N i).card : ℝ) ≤ 667 := by linarith
    exact_mod_cast w
  obtain ⟨P,hP⟩ := best G (inside G H)
  let B := P.biUnion (fun e => e.toFinset.biUnion N)
  have size : B.card ≤ P.card*1334 := by
    apply card_biUnion_le_card_mul
    intro e he
    have c := (memIn.mp (hP.1 he))
    have z := card_biUnion_le_card_mul e.toFinset N 667
      (fun i hi => few i (c.2 i (Sym2.mem_toFinset.mp hi)))
    rw [Sym2.card_toFinset_of_not_isDiag _ (G.not_isDiag_of_mem_edgeFinset
      (by simpa [edges] using c.1 : e ∈ G.edgeFinset))] at z
    exact z
  let F := A \ B
  have sep : separated G F L := by
    intro a ha b hb ab
    by_contra! h
    have ah : a ∈ H := mem_filter.mpr ⟨(mem_sdiff.mp ha).1,h.1⟩
    have bh : b ∈ H := mem_filter.mpr ⟨(mem_sdiff.mp hb).1,h.2⟩
    obtain ⟨e,he,i,hi,j⟩ := blocks hP ab (pairIn.mpr ⟨ab,ah,bh⟩)
    have hit (u) (hu : u ∈ H) (ui : G.Adj u i) : u ∈ B :=
      mem_biUnion.mpr ⟨e,he,mem_biUnion.mpr ⟨i,Sym2.mem_toFinset.mpr hi,
        mem_filter.mpr ⟨hu,ui.symm⟩⟩⟩
    exact j.elim (fun t => (mem_sdiff.mp ha).2 (hit a ah t))
      (fun t => (mem_sdiff.mp hb).2 (hit b bh t))
  obtain ⟨M,hm⟩ := best G (inside G A)
  obtain ⟨W,hw⟩ := best G (inside G F)
  have sub : F ⊆ A := sdiff_subset
  have pp := hm.2.2 P (hP.1.trans (monoIn (filter_subset ..))) hP.2.1
  have ww := hm.2.2 W (hw.1.trans (monoIn sub)) hw.2.1
  have bs : (B.card : ℝ) ≤ 1334*M.card := by
    exact_mod_cast (show B.card ≤ 1334*M.card by
      rw [Nat.mul_comm]; exact size.trans (Nat.mul_le_mul_right _ pp))
  refine ⟨M,hm.1,hm.2.1,?_⟩
  apply restore (Y:=∑ e ∈ inside G F, x e) (Nat.cast_nonneg _)
  · exact (lossCard hx A B).trans (add_le_add le_rfl bs)
  · apply (last G x hx A F sub cap sep W hw).trans
    have g : (W.card : ℝ) ≤ M.card := by exact_mod_cast ww
    have d := mul_le_mul_of_nonneg_left g (Nat.cast_nonneg (α:=ℝ) (degreeBound G))
    linarith only [g,d]

theorem h2_of_residual (last : Residual) : OMA.R_arxiv_1812_05930_R1.H2 :=
  h2_of_capped (omitHigh last)

end
end IM

namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

lemma orient (L : Fin n → ℝ) :
    ∃ a b : Sym2 (Fin n) → Fin n, ∀ e, s(a e,b e) = e ∧ L (b e) ≤ L (a e) := by
  have pair (e : Sym2 (Fin n)) : ∃ a b, s(a,b) = e ∧ L b ≤ L a := by
    induction e using Sym2.inductionOn with
    | _ i j =>
      rcases le_total (L i) (L j) with h|h
      · exact ⟨j,i,Sym2.eq_swap,h⟩
      · exact ⟨i,j,rfl,h⟩
  choose a b h using pair
  exact ⟨a,b,h⟩

lemma incidence (G : SimpleGraph (Fin n)) (E : Finset (Sym2 (Fin n)))
    (sub : E ⊆ edges G) (x : Sym2 (Fin n) → ℝ) (p : Fin n → ℝ)
    (a b : Sym2 (Fin n) → Fin n) (eq : ∀ e, s(a e,b e) = e) :
    (∑ e ∈ E, x e * (p (a e)+p (b e))) = ∑ i, star E x i * p i := by
  classical
  unfold star
  simp_rw [sum_filter,sum_mul]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro e he
  have adj : G.Adj (a e) (b e) := by
    have q : s(a e,b e) ∈ edges G := (eq e).symm ▸ sub he
    simpa [edges] using q
  have mem (i : Fin n) : i ∈ e ↔ i = a e ∨ i = b e := by
    exact (show i ∈ e ↔ i ∈ s(a e,b e) by rw [eq]).trans Sym2.mem_iff
  have s (i : Fin n) : (if i ∈ e then x e else 0)*p i =
      (if i = a e then x e*p (a e) else 0) + (if i = b e then x e*p (b e) else 0) := by
    by_cases h : i = a e
    · simp [mem,h,adj.ne]
    by_cases j : i = b e
    · simp [mem,j,adj.ne.symm]
    simp [mem,h,j]
  simp_rw [s,sum_add_distrib]
  simp [mul_add]

def charge (L p : Fin n → ℝ) (i j : Fin n) :=
  p i * (1/L i) + p j * (1/L j)

lemma chargeBound (hx : feasible G x) (A : Finset (Fin n)) (sub : E ⊆ inside G A)
    (a b : Sym2 (Fin n) → Fin n) (eq : ∀ e, s(a e,b e) = e)
    (p : Fin n → ℝ) (nn : ∀ i, 0 ≤ p i) :
    (∑ e ∈ E, x e * charge (star (inside G A) x) p (a e) (b e)) ≤ ∑ i, p i := by
  let L := star (inside G A) x
  have es : E ⊆ edges G := sub.trans (filter_subset ..)
  apply le_trans (incidence G E es x (fun i => p i * (1/L i)) a b eq).le
  apply sum_le_sum
  intro i _
  have g : star E x i ≤ L i := sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ sub) (fun e he _ => hx.1 _ (memIn.mp (mem_filter.mp he).1).1)
  have t : 0 ≤ star E x i := sum_nonneg (fun e he => hx.1 e (es (mem_filter.mp he).1))
  have b := nn i
  rcases (t.trans g).eq_or_lt with k|k
  · simp [← k,b]
  · apply (mul_le_mul_of_nonneg_right g (mul_nonneg b (by positivity : 0 ≤ 1/L i))).trans
    exact le_of_eq (by field_simp)

lemma starPos (hx : feasible G x) {e : Sym2 (Fin n)} (he : e ∈ inside G A)
    (pos : 0 < x e) {i : Fin n} (hi : i ∈ e) : 0 < star (inside G A) x i := by
  apply pos.trans_le
  apply single_le_sum _ (mem_filter.mpr ⟨he,hi⟩)
  intro f hf
  exact hx.1 _ (memIn.mp (mem_filter.mp hf).1).1

def priceOn (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) (L p : Fin n → ℝ) :=
  (∀ i, 0 ≤ p i) ∧ ∀ i ∈ J, ∀ j ∈ J, G.Adj i j → L j ≤ L i →
    rows (L i) (L j) (p i) (p j)

lemma asym {L p : Fin n → ℝ} (pr : priceOn G A L p)
    (ha : a ∈ A) (hb : b ∈ A) (adj : G.Adj a b) : 1.25 ≤ p a + 1.5*p b := by
  rcases le_total (L b) (L a) with g|g
  · exact (pr.2 _ ha _ hb adj g).2.2.1
  · exact (pr.2 _ hb _ ha adj.symm g).2.2.2.1

def budget (G : SimpleGraph (Fin n)) (k : ℕ) :=
  (1.25*(degreeBound G : ℝ)+418000)*k

def free (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (P : Finset (Sym2 (Fin n))) := by
  classical
  exact F.filter fun i => ∀ e ∈ P, ∀ j ∈ e, ¬ G.Adj i j

lemma memFree {i : Fin n} : i ∈ free G A M ↔ i ∈ A ∧ ∀ e ∈ M, ∀ j ∈ e, ¬ G.Adj i j := by
  classical
  exact mem_filter

def Prices (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (L : Fin n → ℝ) (k : ℕ) :=
  ∀ P, P ⊆ inside G F → inducedMatching G P →
    ∃ p, priceOn G (free G F P) L p ∧ (∑ i, p i) + 1.25*degreeBound G*P.card ≤ budget G k

def PriceBound : Prop := ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Sym2 (Fin n) → ℝ), feasible G x → ∀ A F, F ⊆ A → capped G A x →
    separated G F (star (inside G A) x) → ∀ M, Best G (inside G F) M →
      Prices G F (star (inside G A) x) M.card

end
end IM


namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

def stable (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj i j

/- Adapted from @ryansolves' induced_bipartite_private_cover.
   Retain the centers and the two endpoints of every chosen pair. -/
theorem cover {F : Finset (Fin n)} (aF : A ⊆ F) (bF : B ⊆ F)
    (apart : Disjoint A B) (left : stable G A) (right : stable G B)
    (live : ∀ v ∈ B, ∃ u ∈ A, G.Adj u v) :
    ∃ S M, S ⊆ A ∧ M ⊆ inside G F ∧ inducedMatching G M ∧ M.card = S.card ∧
      (∀ j ∈ B, ∃ i ∈ S, G.Adj i j) ∧
      ∀ e ∈ M, ∃ i ∈ S, ∃ j ∈ B, e = s(i,j) := by
  classical
  let Covers (S : Finset (Fin n)) := ∀ v ∈ B, ∃ u ∈ S, G.Adj u v
  let F := A.powerset.filter Covers
  have mem (S) : S ∈ F ↔ S ⊆ A ∧ Covers S := by simp [F]
  obtain ⟨S,hS,minS⟩ := F.exists_min_image Finset.card ⟨A,(mem _).mpr ⟨Finset.Subset.rfl,live⟩⟩
  obtain ⟨sub,cover⟩ := (mem S).mp hS
  have private_nbr (a : S) : ∃ v ∈ B, G.Adj a.val v ∧ ∀ u ∈ S, G.Adj u v → u = a.val := by
    have indispensable : ¬Covers (S.erase a.val) := by
      intro good
      have small := minS _ ((mem _).mpr ⟨(Finset.erase_subset _ _).trans sub,good⟩)
      exact (Finset.card_erase_lt_of_mem a.property).not_ge small
    change ¬ ∀ v ∈ B, ∃ u ∈ S.erase a.val, G.Adj u v at indispensable
    push Not at indispensable
    obtain ⟨v,vb,excl⟩ := indispensable
    have unique {u} (h : u ∈ S) (adj : G.Adj u v) : u = a.val := by
      by_contra hne
      exact excl u (Finset.mem_erase.mpr ⟨hne,h⟩) adj
    obtain ⟨u,hu,uv⟩ := cover v vb
    exact ⟨v,vb,(unique hu uv) ▸ uv,fun _ h adj => unique h adj⟩
  choose y yB reaches priv using private_nbr
  let edge (a : S) : Sym2 (Fin n) := s(a.val,y a)
  let M := Finset.univ.image edge
  have aA (a : S) : a.val ∈ A := sub a.property
  have sep := Finset.disjoint_left.mp apart
  have inj : Function.Injective edge := by
    intro a b he
    have hb : a.val ∈ edge b := he ▸ Sym2.mem_mk_left ..
    rcases Sym2.mem_iff.mp hb with eq|eq
    · exact Subtype.ext eq
    · exact (sep (aA a) (eq ▸ yB b)).elim
  have card : M.card = S.card := by simp [M,Finset.card_image_of_injective _ inj]
  have induced : inducedMatching G M := by
    apply induced_iff_endpoints.mpr
    constructor
    · intro e he
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
      simpa [edge,edges] using reaches a
    · intro e he f hf u ue v vf adj
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hf
      apply congrArg edge
      apply Subtype.ext
      rcases Sym2.mem_iff.mp ue with rfl|rfl <;> rcases Sym2.mem_iff.mp vf with rfl|rfl
      · exact (left _ (aA a) _ (aA b) adj).elim
      · exact priv b a.val a.property adj
      · exact (priv a b.val b.property adj.symm).symm
      · exact (right _ (yB a) _ (yB b) adj).elim
  refine ⟨S,M,sub,?_,induced,card,cover,?_⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact pairIn.mpr ⟨reaches a,aF (aA a),bF (yB a)⟩
  · intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact ⟨a,a.property,y a,yB a,rfl⟩

variable [DecidableRel G.Adj]
def around (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) :=
  S.biUnion fun i => G.neighborFinset i

lemma memAround : b ∈ around G A ↔ ∃ i ∈ A, G.Adj i b := by simp [around]

lemma renew {k : ℕ} {L : Fin n → ℝ} (prices : Prices G A L k)
    (sub : M ⊆ inside G A) (im : inducedMatching G M) (S : Finset (Fin n))
    (sz : S.card ≤ M.card) :
    ∃ q, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) ≤ budget G k ∧
      (∀ i ∈ around G S, 1.25 ≤ q i) ∧
      ∀ i ∈ free G A M, ∀ j ∈ free G A M, G.Adj i j →
        0 < L j → L j ≤ L i → rate (L i) (L j) ≤ charge L q i j := by
  classical
  obtain ⟨p,hp,cost⟩ := prices M sub im
  let U := around G S
  have eq : degreeBound G = G.maxDegree := by unfold degreeBound; congr 1
  have card : U.card ≤ M.card * degreeBound G := by
    apply le_trans _ (Nat.mul_le_mul_right _ sz)
    apply card_biUnion_le_card_mul
    intro i hi
    rw [G.card_neighborFinset_eq_degree,eq]
    exact G.degree_le_maxDegree _
  let q := fun i => p i + if i ∈ U then (1.25:ℝ) else 0
  have le (i) : p i ≤ q i := le_add_of_nonneg_right (by split <;> norm_num)
  refine ⟨q,fun i => (hp.1 i).trans (le i),?_,?_,?_⟩
  · unfold q
    rw [sum_add_distrib,← sum_filter]
    have uu : univ.filter (fun i => i ∈ U) = U := by ext; simp
    rw [uu,sum_const,nsmul_eq_mul]
    have bound : (U.card : ℝ) ≤ (M.card : ℝ)*degreeBound G := by exact_mod_cast card
    linarith only [bound,cost]
  · intro i hi
    change i ∈ U at hi
    simp only [q,if_pos hi]
    linarith [hp.1 i]
  · intro i hi j hj adj pos ord
    apply (row_rate pos ord (hp.2 i hi j hj adj ord)).trans
    have pi := pos.trans_le ord
    exact add_le_add (mul_le_mul_of_nonneg_right (le i) (by positivity))
      (mul_le_mul_of_nonneg_right (le j) (by positivity))

end
end IM


namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

lemma rateTwo (h l : ℝ) : rate h l ≤ 2 := by
  unfold rate
  split <;> exact min_le_left ..

lemma paid {p h : ℝ} (pos : 0 < h) (lo : h ≤ 0.54) (pr : 1.25 ≤ p) :
    2 ≤ p*(1/h) := by
  rw [← mul_div_assoc,mul_one]
  exact (le_div_iff₀ pos).mpr (by linarith)

lemma highStable {L : Fin n → ℝ} (sep : separated G A L) :
    stable G (A.filter fun i => 0.50075 < L i) := by
  intro i hi j hj adj
  obtain ⟨ia,il⟩ := mem_filter.mp hi
  obtain ⟨ja,jl⟩ := mem_filter.mp hj
  exact (sep i ia j ja adj).elim (not_le.mpr il) (not_le.mpr jl)

variable [DecidableRel G.Adj]
lemma threshold {L p : Fin n → ℝ} {k : ℕ} (sep : separated G A L)
    (prices : Prices G A L k) (init : priceOn G A L p)
    (z : ℝ) (zp : 0 < z) (zl : z < 1) :
    ∃ q, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) ≤ budget G k ∧
      ∀ a ∈ A, ∀ b ∈ A, G.Adj a b → 0 < L b → L b ≤ L a →
        bill (L a) (L b) (p a) (p b) z ≤ charge L q a b := by
  classical
  let H := A.filter fun i => 0.50075 < L i
  let U := A.filter fun i => 4*p i < z ∧ ∃ j ∈ H, G.Adj j i
  have st : stable G H := highStable sep
  have apart : Disjoint H U := by
    apply disjoint_left.mpr
    intro i hi ui
    obtain ⟨j,hj,adj⟩ := (mem_filter.mp ui).2.2
    exact st j hj i hi adj
  have su : stable G U := by
    intro i hi j hj adj
    obtain ⟨ia,pi,_⟩ := mem_filter.mp hi
    obtain ⟨ja,pj,_⟩ := mem_filter.mp hj
    linarith only [asym init ia ja adj,pi,pj,zl]
  obtain ⟨R,P,rh,pA,im,sz,cov,ends⟩ := cover (F:=A)
    (filter_subset ..) (filter_subset ..) apart st su (fun i hi => (mem_filter.mp hi).2.2)
  obtain ⟨q,nn,cost,pay,rest⟩ := renew prices pA im R sz.ge
  refine ⟨q,nn,cost,?_⟩
  intro a ha b hb ab lp ord
  have hp := lp.trans_le ord
  have x := mul_nonneg (nn a) (by positivity : 0 ≤ 1/L a)
  have y := mul_nonneg (nn b) (by positivity : 0 ≤ 1/L b)
  have nnc : 0 ≤ charge L q a b := add_nonneg x y
  unfold bill
  by_cases sm : z < stay (p a) (p b)
  · have m : max (p a) (p b) < 1.25-0.375*z := by
      have j := (lt_min_iff.mp sm).2
      rcases lt_max_iff.mp j with j|j <;> linarith
    have low : ¬ 4*p b < z := by
      linarith only [m,le_max_left (p a) (p b),asym init ha hb ab]
    rw [if_pos sm,if_neg low,add_zero]
    have alt (i) (hi : i ∈ A) (pi : p i ≤ max (p a) (p b)) :
        i ∈ free G A P ∨ (L i ≤ 0.54 ∧ 1.25 ≤ q i) := by
      by_cases g : i ∈ around G R
      · obtain ⟨j,hj,ji⟩ := memAround.mp g
        obtain ⟨ja,jl⟩ := mem_filter.mp (rh hj)
        have u := (sep j ja i hi ji).resolve_left (not_le.mpr jl)
        exact .inr ⟨by linarith,pay i g⟩
      left
      apply memFree.mpr
      refine ⟨hi,?_⟩
      intro e he j hj ij
      obtain ⟨u,hu,v,hv,rfl⟩ := ends e he
      rcases Sym2.mem_iff.mp hj with rfl|rfl
      · exact g (memAround.mpr ⟨_,hu,ij.symm⟩)
      · obtain ⟨ja,pj,_⟩ := mem_filter.mp hv
        linarith only [asym init hi ja ij,pi,pj,m]
    rcases alt a ha (le_max_left ..) with fa|⟨lo,pay⟩
    · rcases alt b hb (le_max_right ..) with fb|⟨lo,pay⟩
      · exact rest _ fa _ fb ab lp ord
      · exact (rateTwo ..).trans ((paid lp lo pay).trans (le_add_of_nonneg_left x))
    · exact (rateTwo ..).trans ((paid hp lo pay).trans (le_add_of_nonneg_right y))
  · rw [if_neg sm,zero_add]
    split
    · rename_i cheap
      unfold boost
      split
      · rename_i g
        have h : b ∈ U := mem_filter.mpr ⟨hb,cheap,a,mem_filter.mpr ⟨ha,g.2⟩,ab⟩
        have y' := mul_le_mul_of_nonneg_right (pay b (memAround.mpr (cov b h)))
          (by positivity : 0 ≤ 1/L b)
        exact y'.trans (le_add_of_nonneg_left x)
      · exact nnc
    · exact nnc

end
end IM

namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

variable [DecidableRel G.Adj]

def hot (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : Fin n → ℝ)
    (i : Fin n) (r : ℝ) := (G.neighborFinset i).filter fun j => r < L j

lemma hotSize (hx : feasible G x) {i : Fin n} {r : ℝ} {m : ℕ} (hm : 0 < (m:ℝ))
    (h : 1+1/(m:ℝ) ≤ star (inside G A) x i + r) :
    (hot G (star (inside G A) x) i r).card ≤ m := by
  let L := star (inside G A) x
  have b : (hot G L i r).card * (1/(m:ℝ)) ≤ 1 := by
    apply sparse hx i
    intro j hj
    obtain ⟨ji,z⟩ := mem_filter.mp hj
    have ij := (G.mem_neighborFinset i j).mp ji
    refine ⟨ij,?_⟩
    unfold L at z
    linarith only [starRow (A:=A) hx ij,h,z]
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hm,one_mul] at b
  exact_mod_cast b

set_option maxHeartbeats 800000 in
lemma extreme {F : Finset (Fin n)} (hx : feasible G x) (A : Finset (Fin n))
    (hm : Best G (inside G F) M)
    (prices : Prices G F (star (inside G A) x) M.card) :
    let L := star (inside G A) x
    ∃ p, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ budget G M.card + 500*M.card ∧
      ∀ a ∈ F, ∀ b ∈ F, G.Adj a b → 0 < L b → L b ≤ L a →
        third (L a) (L b) ≤ charge L p a b := by
  classical
  intro L
  obtain ⟨u,v,rep⟩ := orient L
  let T := (inside G F).filter fun e => 0.82 ≤ L (u e) ∧ 0.475 ≤ L (v e)
  obtain ⟨P,hP⟩ := best G T
  have sub : P ⊆ inside G F := hP.1.trans (filter_subset ..)
  have size := hm.2.2 P sub hP.2.1
  obtain ⟨q,nn,cost,pay,rest⟩ := renew prices sub hP.2.1 (P.image v) card_image_le
  let B := P.biUnion fun e => hot G L (u e) 0.19 ∪ hot G L (v e) 0.54
  have sz : B.card ≤ M.card * 167 := by
    apply le_trans _ (Nat.mul_le_mul_right _ size)
    apply card_biUnion_le_card_mul
    intro e he
    obtain ⟨a,b⟩ := (mem_filter.mp (hP.1 he)).2
    have h : (hot G L (u e) 0.19).card ≤ 100 :=
      hotSize hx (by norm_num) (by change 1 + _ ≤ L _ + _; linarith only [a])
    have l : (hot G L (v e) 0.54).card ≤ 67 :=
      hotSize hx (by norm_num) (by change 1 + _ ≤ L _ + _; linarith only [b])
    exact (card_union_le ..).trans (Nat.add_le_add h l)
  let p := fun i => q i + if i ∈ B then (2.9:ℝ) else 0
  have le (i) : q i ≤ p i := le_add_of_nonneg_right (by split <;> norm_num)
  have pp (i) := (nn i).trans (le i)
  refine ⟨p,pp,?_,?_⟩
  · unfold p
    rw [sum_add_distrib,← sum_filter]
    have uu : univ.filter (fun i => i ∈ B) = B := by ext; simp
    rw [uu,sum_const,nsmul_eq_mul]
    have bs : (B.card : ℝ) ≤ M.card * (167:ℝ) := by exact_mod_cast sz
    linarith only [cost,bs,Nat.cast_nonneg (α:=ℝ) M.card]
  intro a ha b hb ab lp ord
  have hp := lp.trans_le ord
  have ap := mul_nonneg (pp a) (by positivity : 0 ≤ 1/L a)
  have bp := mul_nonneg (pp b) (by positivity : 0 ≤ 1/L b)
  have touch (i) (hi : i ∈ F) (il : 0.19 < L i) :
      i ∈ free G F P ∨ 2.9 ≤ p i ∨ (L i ≤ 0.54 ∧ 1.25 ≤ p i) := by
    by_cases g : i ∈ free G F P
    · exact .inl g
    right
    by_cases hit : i ∈ B
    · left
      simp only [p,if_pos hit]
      linarith [nn i]
    rw [memFree] at g
    have h : ¬ ∀ e ∈ P, ∀ j ∈ e, ¬ G.Adj i j := fun z => g ⟨hi,z⟩
    push Not at h
    obtain ⟨e,he,j,hj,ij⟩ := h
    have mem : j = u e ∨ j = v e := Sym2.mem_iff.mp
      (show j ∈ s(u e,v e) by rw [(rep e).1]; exact hj)
    rcases mem with hjj|hjj <;> rw [hjj] at ij
    · exact (hit (mem_biUnion.mpr ⟨e,he,mem_union_left _
        (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr ij.symm,il⟩)⟩)).elim
    · right
      refine ⟨le_of_not_gt fun t => hit (mem_biUnion.mpr ⟨e,he,mem_union_right _
        (mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr ij.symm,t⟩)⟩),?_⟩
      exact (pay i (memAround.mpr ⟨_,mem_image_of_mem v he,ij.symm⟩)).trans (le i)
  have full (i) (pos : 0 < L i) (g : 2.9 ≤ p i) : 2.9 ≤ p i*(1/L i) := by
    have one : L i ≤ 1 := starOne hx i
    rw [← mul_div_assoc,mul_one]
    exact (le_div_iff₀ pos).mpr (by linarith)
  unfold third
  split
  · rename_i h
    have t : s(a,b) ∈ T := by
      apply mem_filter.mpr
      refine ⟨pairIn.mpr ⟨ab,ha,hb⟩,?_⟩
      have g := (rep s(a,b)).2
      rcases Sym2.eq_iff.mp (rep s(a,b)).1 with ⟨e,f⟩|⟨e,f⟩ <;>
        rw [e,f] at g ⊢
      · exact h
      · constructor <;> linarith [h.1,h.2]
    have bd : 1.25*(1/L b) ≤ 2.9 := by
      rw [← mul_div_assoc,mul_one]
      exact (div_le_iff₀ lp).mpr (by linarith [h.2])
    obtain ⟨e,he,i,hi,adj⟩ := blocks hP ab t
    unfold charge
    rcases adj with ai|bi
    · rcases touch a ha (by linarith [h.1]) with j|j|j
      · exact ((memFree.mp j).2 _ he _ hi ai).elim
      · linarith only [bd,full a hp j,bp]
      · linarith [j.1,h.1]
    · rcases touch b hb (by linarith [h.2]) with j|j|j
      · exact ((memFree.mp j).2 _ he _ hi bi).elim
      · linarith only [bd,full b lp j,ap]
      · exact (mul_le_mul_of_nonneg_right j.2 (by positivity)).trans (le_add_of_nonneg_left ap)
  split
  · rename_i bl
    unfold charge
    rcases touch a ha (bl.trans_le ord) with fa|j|j
    · rcases touch b hb bl with fb|j|j
      · exact (rest a fa b fb ab lp ord).trans (add_le_add
          (mul_le_mul_of_nonneg_right (le a) (by positivity))
          (mul_le_mul_of_nonneg_right (le b) (by positivity)))
      · linarith only [rateTwo (L a) (L b),full b lp j,ap]
      · linarith only [rateTwo (L a) (L b),paid lp j.1 j.2,ap]
    · linarith only [rateTwo (L a) (L b),full a hp j,bp]
    · linarith only [rateTwo (L a) (L b),paid hp j.1 j.2,bp]
  · exact add_nonneg ap bp

end
end IM

namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

theorem residual_of_prices (main : PriceBound) : Residual := by
  classical
  intro n G inst x hx A F sub cap sep M hm
  let L := star (inside G A) x
  have prices := main G x hx A F sub cap sep M hm
  obtain ⟨p,hp,cost⟩ := prices ∅ (empty_subset _) (by simp [inducedMatching])
  have eq : free G F ∅ = F := by ext; simp [memFree]
  rw [eq] at hp
  simp only [card_empty,Nat.cast_zero,mul_zero,add_zero] at cost
  obtain ⟨a,b,rep⟩ := orient L
  let S := (inside G F).filter fun e => 0 < x e
  have incl : S ⊆ inside G A := (filter_subset ..).trans (monoIn sub)
  have total : (∑ e ∈ S, x e) = ∑ e ∈ inside G F, x e := by
    refine sum_subset (filter_subset ..) ?_
    intro e he out
    have g := hx.1 _ (memIn.mp he).1
    exact le_antisymm (le_of_not_gt fun t => out (mem_filter.mpr ⟨he,t⟩)) g
  have data (e) (he : e ∈ S) : G.Adj (a e) (b e) ∧ a e ∈ F ∧ b e ∈ F ∧
      0 < L (b e) ∧ L (b e) ≤ L (a e) := by
    have j : s(a e,b e) ∈ inside G F := by rw [(rep e).1]; exact (mem_filter.mp he).1
    obtain ⟨ab,ai,bi⟩ := pairIn.mp j
    refine ⟨ab,ai,bi,starPos hx (incl he) (mem_filter.mp he).2 ?_,(rep e).2⟩
    exact (show b e ∈ s(a e,b e) → b e ∈ e from fun h => by rw [(rep e).1] at h; exact h) (Sym2.mem_mk_right ..)
  rw [← total]
  apply weighted S x (fun e => L (a e)) (fun e => L (b e))
    (fun e => p (a e)) (fun e => p (b e)) (budget G M.card) M.card
  · intro e he
    obtain ⟨ab,ai,bi,lp,ord⟩ := data e he
    refine ⟨(mem_filter.mp he).2.le,lp,ord,starOne hx _,?_,
      cap _ (sub ai) _ (sub bi) ab,hp.2 _ ai _ bi ab ord⟩
    exact (sep _ ai _ bi ab).elim (fun h => ord.trans h) id
  · exact (chargeBound hx A incl a b (fun e => (rep e).1) p hp.1).trans cost
  · intro z zp zl
    obtain ⟨q,nn,c,j⟩ := threshold sep prices hp z zp zl
    apply le_trans _ ((chargeBound hx A incl a b (fun e => (rep e).1) q nn).trans c)
    apply sum_le_sum
    intro e he
    obtain ⟨ab,ai,bi,lp,ord⟩ := data e he
    exact mul_le_mul_of_nonneg_left (j _ ai _ bi ab lp ord) (mem_filter.mp he).2.le
  · obtain ⟨q,nn,c,j⟩ := extreme hx A hm prices
    apply le_trans _ ((chargeBound hx A incl a b (fun e => (rep e).1) q nn).trans c)
    apply sum_le_sum
    intro e he
    obtain ⟨ab,ai,bi,lp,ord⟩ := data e he
    exact mul_le_mul_of_nonneg_left (j _ ai _ bi ab lp ord) (mem_filter.mp he).2.le

theorem h2_of_prices (main : PriceBound) : OMA.R_arxiv_1812_05930_R1.H2 :=
  h2_of_residual (residual_of_prices main)

end
end IM



/- Finite packing to prices, with no algorithm or optimum oracle.
   Credit: @GearoidDC. The separation theorem is from Mathlib. -/
namespace IM
open Finset
noncomputable section

theorem dual {V R : Type} [Fintype V] [Fintype R]
    (A : V → R → ℝ) (b : R → ℝ) (Q : ℝ) (pos : 0 < Q)
    (bound : ∀ w : R → ℝ, (∀ r, 0 ≤ w r) →
      (∀ i, (∑ r, w r * A i r) ≤ 1) → (∑ r, w r * b r) ≤ Q) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ Q ∧
      ∀ r, b r ≤ ∑ i, p i * A i r := by
  classical
  let S : Set (R → ℝ) := insert 0 (Set.range fun i => Q • A i)
  let T : Set (R → ℝ) := {y | ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) ≤ Q ∧
      ∀ r, y r = ∑ i, p i * A i r}
  have sub : S ⊆ T := by
    rintro y (rfl|⟨i,rfl⟩)
    · exact ⟨fun _ => 0,by simp,by simpa using pos.le,by simp⟩
    · refine ⟨fun j => if j = i then Q else 0,?_,?_,?_⟩
      · intro j; dsimp; split <;> linarith
      · simp
      · intro r; simp [ite_mul]
  have cv : Convex ℝ T := by
    rintro y ⟨p,hp,sp,yp⟩ z ⟨q,hq,sq,zq⟩ a d ha hd h
    refine ⟨fun i => a*p i+d*q i,fun i => add_nonneg (mul_nonneg ha (hp i))
      (mul_nonneg hd (hq i)),?_,?_⟩
    · rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left sp ha,mul_le_mul_of_nonneg_left sq hd,
        congrArg (· * Q) h]
    · intro r
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,yp,zq,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
  by_contra fail
  have dis : Disjoint (convexHull ℝ S) (Set.Ici b) := by
    rw [Set.disjoint_left]
    intro y hy hb
    obtain ⟨p,hp,sp,yp⟩ := convexHull_min sub cv hy
    exact fail ⟨p,hp,sp,fun r => (show b r ≤ y r from hb r).trans_eq (yp r)⟩
  have fin : S.Finite := (Set.finite_range _).insert _
  obtain ⟨f,u,v,fu,uv,vf⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ S) (fin.isCompact_convexHull ℝ) (convex_Ici b) isClosed_Ici dis
  have zero := fu 0 (subset_convexHull ℝ S (Set.mem_insert _ _))
  rw [map_zero] at zero
  have top : v < f b := vf b (Set.mem_Ici.mpr le_rfl)
  let e (r : R) : R → ℝ := fun s => if r = s then 1 else 0
  let w (r : R) := f (e r)
  have nn (r : R) : 0 ≤ w r := by
    by_contra! h
    let d := (f b - v)/(-w r)
    have dp : 0 < d := div_pos (sub_pos.mpr top) (neg_pos.mpr h)
    have g : b ≤ b + d • e r := by
      intro i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,e]
      split <;> linarith
    have j := vf _ (Set.mem_Ici.mpr g)
    rw [map_add,map_smul,smul_eq_mul] at j
    have k : d * (-w r) = f b-v := div_mul_cancel₀ _ (neg_ne_zero.mpr h.ne)
    unfold w at k
    linarith
  have lin (y : R → ℝ) : f y = ∑ r, w r*y r := by
    have eq : (∑ r, y r • e r) = y := by
      ext i
      simp [Finset.sum_apply,e,mul_ite]
    calc
      _ = f (∑ r, y r • e r) := congrArg f eq.symm
      _ = _ := by
        rw [map_sum]
        exact sum_congr rfl fun r _ => by rw [map_smul,smul_eq_mul,mul_comm]
  have test := bound (fun r => Q/u*w r)
    (fun r => mul_nonneg (div_nonneg pos.le zero.le) (nn r)) (by
      intro i
      have j := fu (Q • A i) (subset_convexHull ℝ S (Set.mem_insert_of_mem _ ⟨i,rfl⟩))
      rw [map_smul,smul_eq_mul,lin] at j
      simp_rw [mul_assoc,← mul_sum]
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ zero).mpr (by linarith only [j]))
  simp_rw [mul_assoc,← mul_sum] at test
  rw [← lin,div_mul_eq_mul_div,div_le_iff₀ zero] at test
  exact (not_le_of_gt (mul_lt_mul_of_pos_left (uv.trans top) pos)) test

end
end IM



namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

/- Each dual row is kept separately. The totals already include the
   multiplier, so even repeated rows on one edge need no merging. -/
structure Flow (n : ℕ) where
  i : Fin n
  j : Fin n
  u : ℝ
  v : ℝ
  z : ℝ
  f : ℝ

def Flow.atV (r : Flow n) (i : Fin n) :=
  (if i = r.i then r.u else 0) + (if i = r.j then r.v else 0)

def Flow.good (r : Flow n) (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) (L : Fin n → ℝ) :=
  s(r.i,r.j) ∈ inside G J ∧ L r.j ≤ L r.i ∧
  0 ≤ r.z ∧ 0 ≤ r.f ∧ r.z ≤ r.u ∧ r.z + r.f ≤ r.v ∧
  (L r.i + L r.j ≤ 1.003 →
    r.f = 0 ∧ 2.5*r.z ≤ r.u+r.v + 2.5*max 0 (L r.i+L r.j-1)*r.z)

def PackBound : Prop := ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x : Sym2 (Fin n) → ℝ), feasible G x → ∀ A F, F ⊆ A → capped G A x →
    separated G F (star (inside G A) x) → ∀ M, Best G (inside G F) M →
    ∀ P, P ⊆ inside G F → inducedMatching G P →
    ∀ {R : Type} [Fintype R] (r : R → Flow n),
      (∀ t, (r t).good G (free G F P) (star (inside G A) x)) →
      (∀ i, (∑ t, (r t).atV i) ≤ 1) →
      (∑ t, (2*(r t).z+(r t).f)) ≤
        2*(degreeBound G : ℝ)*(M.card-P.card : ℝ)+668800*M.card

def allowed (h l : ℝ) (k : Fin 5) : Prop :=
  k = 0 ∨ k = 1 ∨ (k = 2 ∧ 1.003 < h+l) ∨ (k = 3 ∧ 1.003 < h+l) ∨
    (k = 4 ∧ h+l ≤ 1.003 ∧ 1 < h+l ∧ h ≤ 0.53)

def col (L : Fin n → ℝ) (a b : Fin n) (k : Fin 5) (w : ℝ) : Flow n :=
  ⟨a,b, w * (if k = 1 then 1.5 else if k = 3 then 0 else
        if k = 4 then 0.625*(1/L a) else 1),
    w * (if k = 0 then 1.5 else if k = 4 then 0.625*(1/L b) else 1),
    if k = 3 then 0 else w, if k = 3 then w else 0⟩

lemma col_good {L : Fin n → ℝ} (he : s(a,b) ∈ inside G A) (ord : L b ≤ L a)
    {k : Fin 5} (g : allowed (L a) (L b) k) {w : ℝ} (wn : 0 ≤ w) :
    (col L a b k w).good G A L := by
  have t := mul_nonneg (le_max_left (0:ℝ) (L a+L b-1)) wn
  rcases g with rfl|rfl|⟨rfl,z⟩|⟨rfl,z⟩|⟨rfl,_,s,u⟩
  · simp +decide [Flow.good,col,he,ord,wn]
    try constructor
    all_goals intros; linarith
  · simp +decide [Flow.good,col,he,ord,wn]
    try constructor
    all_goals intros; linarith
  · simp +decide [Flow.good,col,he,ord,wn]
    intro i
    linarith
  · simp +decide [Flow.good,col,he,ord,wn]
    intro i
    linarith
  · have ap : 0 < L a := by linarith
    have bp : 0 < L b := by linarith
    have j : 1.6 ≤ 1/L a := (le_div_iff₀ ap).mpr (by linarith)
    have m := div_le_div_of_nonneg_left zero_le_one bp ord
    have x := tangent (a:=1) (c:=4) (b:=4) ap (by norm_num) (by norm_num)
    have y := tangent (a:=1) (c:=4) (b:=4) bp (by norm_num) (by norm_num)
    have g := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (L a+L b-1)) wn
    refine ⟨he,ord,wn,le_rfl,?_,?_,fun _ => ⟨rfl,?_⟩⟩
    · change w ≤ w * (0.625*(1/L a))
      linarith only [mul_le_mul_of_nonneg_left j wn]
    · change w+0 ≤ w * (0.625*(1/L b))
      linarith only [mul_le_mul_of_nonneg_left (j.trans m) wn]
    · change 2.5*w ≤ w*(0.625*(1/L a))+w*(0.625*(1/L b))+
        2.5*max 0 (L a+L b-1)*w
      linarith only [g,mul_le_mul_of_nonneg_left x wn,mul_le_mul_of_nonneg_left y wn]

end
end IM



namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

lemma col_at (L : Fin n → ℝ) (a b : Fin n) (k : Fin 5) (w : ℝ) (i : Fin n) :
    w*(col L a b k 1).atV i = (col L a b k w).atV i := by
  simp [Flow.atV,col,mul_ite,mul_add]

lemma col_price (L p : Fin n → ℝ) (a b : Fin n) (k : Fin 5) :
    (∑ i, p i*(col L a b k 1).atV i) =
      p a*(col L a b k 1).u+p b*(col L a b k 1).v := by
  simp [Flow.atV,col,mul_ite,mul_add,sum_add_distrib]

set_option maxHeartbeats 800000 in
lemma prices_of_pack (pack : PackBound) : PriceBound := by
  classical
  intro n G inst x hx A F sub cap sep M hm P ps pi
  let L := star (inside G A) x
  let J := free G F P
  let Q := budget G M.card - 1.25*degreeBound G*P.card
  have pm := hm.2.2 _ ps pi
  have mc : (P.card : ℝ) ≤ M.card := by exact_mod_cast pm
  have dc := mul_le_mul_of_nonneg_left mc (Nat.cast_nonneg (α:=ℝ) (degreeBound G))
  by_cases z : M.card = 0
  · have g : P.card = 0 := by omega
    refine ⟨fun _ => 0,⟨fun _ => le_rfl,?_⟩,by simp [budget,z,g]⟩
    intro i hi j hj ij _
    obtain ⟨e,he,_⟩ := blocks hm ij (pairIn.mpr ⟨ij,(memFree.mp hi).1,(memFree.mp hj).1⟩)
    exact (Nat.ne_of_gt (card_pos.mpr ⟨e,he⟩) z).elim
  have pos : 0 < Q := by
    have mp : 0 < (M.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    unfold Q budget
    linarith only [dc,mp]
  let R := { t : Fin n × Fin n × Fin 5 //
    s(t.1,t.2.1) ∈ inside G J ∧ L t.2.1 ≤ L t.1 ∧ allowed (L t.1) (L t.2.1) t.2.2 }
  let c (t : R) (w : ℝ) := col L t.1.1 t.1.2.1 t.1.2.2 w
  let mat (i : Fin n) (t : R) := (c t 1).atV i
  let rhs (t : R) := 0.625*(2*(c t 1).z+(c t 1).f)
  have bd (w : R → ℝ) (nn : ∀ t, 0 ≤ w t) (small : ∀ i, (∑ t, w t * mat i t) ≤ 1) :
      (∑ t, w t * rhs t) ≤ Q := by
    let r := fun t => c t (w t)
    have fit : ∀ i, (∑ t, (r t).atV i) ≤ 1 := by
      intro i
      apply le_trans _ (small i)
      exact sum_le_sum fun t _ => (col_at L _ _ _ (w t) i).ge
    have good : ∀ t, (r t).good G J L :=
      fun t => col_good t.2.1 t.2.2.1 t.2.2.2 (nn t)
    have b := pack G x hx A F sub cap sep M hm P ps pi r good fit
    have eql : (∑ t, w t * rhs t) = 0.625*(∑ t, (2*(r t).z+(r t).f)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro t _
      simp only [rhs,r,c,col]
      split <;> ring
    rw [eql]
    unfold Q budget
    linarith only [b]
  obtain ⟨p,hp,cost,lower⟩ := dual mat rhs Q pos bd
  refine ⟨p,⟨hp,?_⟩,le_sub_iff_add_le.mp cost⟩
  intro a ha b hb ab ord
  have row (k : Fin 5) (ok : allowed (L a) (L b) k) :
      0.625*(2*(col L a b k 1).z+(col L a b k 1).f) ≤
        p a*(col L a b k 1).u+p b*(col L a b k 1).v := by
    rw [← col_price]
    exact lower ⟨(a,b,k),pairIn.mpr ⟨ab,ha,hb⟩,ord,ok⟩
  change rows (L a) (L b) (p a) (p b)
  refine ⟨hp a,hp b,?_,?_,?_,?_⟩
  · have j := row 0 (.inl rfl)
    simp +decide [col] at j
    linarith only [j]
  · have j := row 1 (.inr (.inl rfl))
    simp +decide [col] at j
    linarith only [j]
  · intro big
    have j := row 2 (Or.inr (Or.inr (Or.inl ⟨rfl,big⟩)))
    have f := row 3 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,big⟩))))
    simp +decide [col] at j f
    constructor <;> linarith only [j,f]
  · intro a1 a2 a3
    have j := row 4 (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,a1,a2,a3⟩))))
    simp +decide [col] at j
    simp only [one_div]
    linarith only [j]

theorem h2_of_pack (pack : PackBound) : OMA.R_arxiv_1812_05930_R1.H2 :=
  h2_of_prices (prices_of_pack pack)

end
end IM



namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

def lowSet (G : SimpleGraph (Fin n)) (F : Finset (Fin n)) (L : Fin n → ℝ) (j : Fin n) :=
  j ∈ F ∧ ∃ i ∈ F, G.Adj i j ∧ 0.50075 < L i ∧ 1.003 < L i+L j

set_option maxHeartbeats 600000 in
lemma lowCap {F : Finset (Fin n)} {k : ℕ} (hx : feasible G x) (A : Finset (Fin n))
    (sep : separated G F (star (inside G A) x))
    (cap : ∀ M, M ⊆ inside G F → inducedMatching G M → M.card ≤ k)
    (st : stable G B) (lo : ∀ j ∈ B, lowSet G F (star (inside G A) x) j) :
    B.card ≤ 222778*k := by
  classical
  let L := star (inside G A) x
  have low (j) (hj : j ∈ B) : L j ≤ 0.50075 := by
    obtain ⟨jf,i,fi,ij,hi,_⟩ := lo j hj
    exact (sep i fi j jf ij).resolve_left (not_le.mpr hi)
  have bin (T : Finset (Fin n)) (sub : T ⊆ B) (close : ∀ i ∈ T, ∀ j ∈ T, L i ≤ L j+0.0015) :
      T.card ≤ 667*k := by
    let H := F.filter fun i => 0.50075 < L i ∧ ∃ j ∈ T, G.Adj i j ∧ 1.003 < L i + L j
    have ts : T ⊆ F := fun _ h => (lo _ (sub h)).1
    have live (j) (hj : j ∈ T) : ∃ i ∈ H, G.Adj i j := by
      obtain ⟨_,i,fi,ij,hi,big⟩ := lo j (sub hj)
      exact ⟨i,mem_filter.mpr ⟨fi,hi,j,hj,ij,big⟩,ij⟩
    have dis : Disjoint H T := disjoint_left.mpr fun i hi ht =>
      (not_le.mpr (mem_filter.mp hi).2.1) (low i (sub ht))
    have stableH : stable G H := by
      intro i hi j hj
      obtain ⟨fi,li,_⟩ := mem_filter.mp hi
      obtain ⟨fj,lj,_⟩ := mem_filter.mp hj
      exact highStable sep _ (mem_filter.mpr ⟨fi,li⟩) _ (mem_filter.mpr ⟨fj,lj⟩)
    obtain ⟨S,P,sh,pf,im,eq,cov,_⟩ := cover (filter_subset ..) ts dis stableH
      (fun i hi j hj => st i (sub hi) j (sub hj)) live
    let U := fun i => T.filter fun j => G.Adj i j
    have coverT : T ⊆ S.biUnion U := by
      intro j hj
      obtain ⟨i,hi,ij⟩ := cov j hj
      exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hj,ij⟩⟩
    have bound (i) (hi : i ∈ S) : (U i).card ≤ 667 := by
      obtain ⟨_,_,u,ut,_,g⟩ := mem_filter.mp (sh hi)
      have j : (U i).card*(0.0015:ℝ) ≤ 1 := by
        apply sparse hx i
        intro v hv
        obtain ⟨vt,iv⟩ := mem_filter.mp hv
        have h := starRow (A:=A) hx iv
        change L i + L v ≤ _ at h
        exact ⟨iv,by linarith only [h,g,close u ut v vt]⟩
      exact_mod_cast (show ((U i).card : ℝ) ≤ 667 by linarith)
    rw [Nat.mul_comm]
    have sk : S.card ≤ k := eq ▸ cap P pf im
    exact (card_le_card coverT).trans ((card_biUnion_le_card_mul _ _ _ bound).trans
      (Nat.mul_le_mul_right _ sk))
  have window (m : ℕ) (T : Finset (Fin n)) (sub : T ⊆ B)
      (up : ∀ i ∈ T, L i ≤ m * (0.0015:ℝ)) : T.card ≤ m*(667*k) := by
    induction m generalizing T with
    | zero =>
      have emp : T = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        obtain ⟨_,i,_,_,_,g⟩ := lo j (sub hj)
        have h := up j hj
        rw [Nat.cast_zero,zero_mul] at h
        unfold L at h
        linarith only [h,g,starOne (A:=A) hx i]
      simp [emp]
    | succ m ih =>
      let S := T.filter fun i => L i ≤ m*(0.0015:ℝ)
      have s : S ⊆ T := filter_subset ..
      have u := ih S (s.trans sub) (fun _ hi => (mem_filter.mp hi).2)
      have w : (T \ S).card ≤ 667*k := by
        apply bin _ (sdiff_subset.trans sub)
        intro i hi j hj
        have v := up i (mem_sdiff.mp hi).1
        rw [Nat.cast_succ] at v
        have t : ¬ L j ≤ m*(0.0015:ℝ) := fun h =>
          (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,h⟩)
        linarith only [v,t]
      rw [Nat.succ_mul]
      have g := card_sdiff_add_card_eq_card s
      omega
  have t := window 334 B (Subset.refl _) (by
    intro i hi
    have h := low i hi
    norm_num
    linarith)
  rw [← Nat.mul_assoc] at t
  exact t

end
end IM

namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

variable {e f : Sym2 (Fin n)} {N : Finset (Sym2 (Fin n))}

def sees (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (i : Fin n) :=
  ∃ j ∈ e, G.Adj i j

def cross (G : SimpleGraph (Fin n)) (e f : Sym2 (Fin n)) :=
  ∃ i ∈ e, sees G f i

lemma crossSelf (he : e ∈ edges G) : cross G e e := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    exact ⟨i,Sym2.mem_mk_left ..,j,Sym2.mem_mk_right ..,by simpa [edges] using he⟩

lemma crossFlip (h : cross G e f) : cross G f e := by
  obtain ⟨i,hi,j,hj,adj⟩ := h
  exact ⟨j,hj,i,hi,adj.symm⟩

lemma imCross (im : inducedMatching G M) (he : e ∈ M) (hf : f ∈ M)
    (h : cross G e f) : e = f := by
  obtain ⟨i,hi,j,hj,adj⟩ := h
  exact (induced_iff_endpoints.mp im).2 e he f hf i hi j hj adj

lemma singleIM (he : e ∈ edges G) : inducedMatching G {e} := by
  apply induced_iff_endpoints.mpr
  exact ⟨singleton_subset_iff.mpr he,fun _ h _ j _ _ _ _ _ =>
    (mem_singleton.mp h).trans (mem_singleton.mp j).symm⟩

lemma blocked (hm : Best G (inside G A) M) (he : e ∈ inside G A) :
    ∃ f ∈ M, cross G e f := by
  induction e using Sym2.inductionOn with
  | _ i j =>
    obtain ⟨f,hf,a,af,h⟩ := blocks hm (pairIn.mp he).1 he
    rcases h with h|h
    · exact ⟨f,hf,i,Sym2.mem_mk_left ..,a,af,h⟩
    · exact ⟨f,hf,j,Sym2.mem_mk_right ..,a,af,h⟩

lemma inFree : e ∈ inside G (free G A M) ↔ e ∈ inside G A ∧ ∀ f ∈ M, ¬ cross G e f := by
  rw [memIn,memIn]
  simp only [memFree,cross,sees]
  grind

lemma joinIM (s : M ⊆ inside G A) (im : inducedMatching G M)
    (t : N ⊆ inside G (free G A M)) (it : inducedMatching G N) :
    M ∪ N ⊆ inside G A ∧ inducedMatching G (M ∪ N) ∧ Disjoint M N := by
  refine ⟨union_subset s (fun _ h => (inFree.mp (t h)).1),?_,?_⟩
  · apply induced_iff_endpoints.mpr
    refine ⟨union_subset im.1 it.1,?_⟩
    intro e he f hf a ha b hb ab
    have h : cross G e f := ⟨a,ha,b,hb,ab⟩
    rcases mem_union.mp he with le|le <;> rcases mem_union.mp hf with lf|lf
    · exact imCross im le lf h
    · exact ((inFree.mp (t lf)).2 _ le (crossFlip h)).elim
    · exact ((inFree.mp (t le)).2 _ lf h).elim
    · exact imCross it le lf h
  · exact disjoint_left.mpr fun e he hn =>
      (inFree.mp (t hn)).2 _ he (crossSelf (im.1 he))

lemma imSub (im : inducedMatching G M) (sub : N ⊆ M) : inducedMatching G N := by
  apply induced_iff_endpoints.mpr
  exact ⟨sub.trans im.1,fun e he f hf => (induced_iff_endpoints.mp im).2 e (sub he) f (sub hf)⟩

def one (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :=
  ∀ M, M ⊆ inside G A → inducedMatching G M → M.card ≤ 1

lemma privateOne (hm : Best G (inside G A) M) (he : e ∈ M) :
    one G (free G A (M.erase e)) := by
  intro N s im
  obtain ⟨j,k,d⟩ := joinIM ((erase_subset e M).trans hm.1) (imSub hm.2.1 (erase_subset ..)) s im
  have b := hm.2.2 _ j k
  rw [card_union_of_disjoint d] at b
  have g := card_erase_add_one he
  omega

lemma privateSelf (hm : Best G (inside G A) M) (he : e ∈ M) :
    e ∈ inside G (free G A (M.erase e)) := by
  exact inFree.mpr ⟨hm.1 he,fun f hf c => (mem_erase.mp hf).1
    (imCross hm.2.1 he (mem_erase.mp hf).2 c).symm⟩

lemma privateCross (small : one G A) (he : e ∈ inside G A) (hf : f ∈ inside G A) :
    cross G e f := by
  by_contra h
  have sub : {e} ⊆ inside G (free G A {f}) :=
    singleton_subset_iff.mpr (inFree.mpr ⟨he,by simpa using h⟩)
  obtain ⟨s,i,d⟩ := joinIM (singleton_subset_iff.mpr hf) (singleIM (memIn.mp hf).1)
    sub (singleIM (memIn.mp he).1)
  have g := small _ s i
  rw [card_union_of_disjoint d,card_singleton,card_singleton] at g
  omega

/- Minimum-cost exchange adapted from @chillout222. -/
theorem optimal (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (c : Sym2 (Fin n) → ℝ) :
    ∃ M, Best G (inside G A) M ∧ ∀ e ∈ M,
      ∀ f ∈ inside G (free G A (M.erase e)), c e ≤ c f := by
  classical
  let S := (inside G A).powerset.filter (Best G (inside G A))
  have mem (M) : M ∈ S ↔ Best G (inside G A) M :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩
  obtain ⟨N,hn⟩ := best G (inside G A)
  obtain ⟨M,hi,least⟩ := S.exists_min_image (fun U => ∑ e ∈ U, c e) ⟨_,(mem N).mpr hn⟩
  have hm := (mem M).mp hi
  refine ⟨M,hm,?_⟩
  intro e he f hf
  obtain ⟨s,i,d⟩ := joinIM ((erase_subset e M).trans hm.1) (imSub hm.2.1 (erase_subset ..))
    (singleton_subset_iff.mpr hf) (singleIM (memIn.mp hf).1)
  have size : (M.erase e ∪ {f}).card = M.card := by
    rw [card_union_of_disjoint d,card_singleton,card_erase_add_one he]
  have ok : Best G (inside G A) (M.erase e ∪ {f}) :=
    ⟨s,i,fun W sw iw => (hm.2.2 W sw iw).trans_eq size.symm⟩
  have v := least _ ((mem _).mpr ok)
  rw [sum_union d,sum_singleton] at v
  linarith only [v,sum_erase_add _ c he]

end
end IM

namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {R : Type} [Fintype R] {r : R → Flow n} {L : Fin n → ℝ}
    {e f : Sym2 (Fin n)}

def visit (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (i : Fin n) : ℝ :=
  ∑ j ∈ e.toFinset, if G.Adj i j then (1:ℝ) else 0

def fee (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (r : Flow n) :=
  (if cross G s(r.i,r.j) e then r.z else 0) + visit G e r.j * r.f

def pay (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (r : Flow n) :=
  visit G e r.i * r.u + visit G e r.j * (r.v-r.f)

def privateZ (J : Finset (Fin n)) (r : Flow n) :=
  if r.i ∈ J ∧ r.j ∈ J then r.z else 0

lemma visitNN (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (i : Fin n) :
    0 ≤ visit G e i := sum_nonneg fun _ _ => by split <;> norm_num

lemma visitHit (h : sees G e a) : 1 ≤ visit G e a := by
  obtain ⟨j,hj,adj⟩ := h
  have g : (if G.Adj a j then (1:ℝ) else 0) ≤ visit G e a := by
    apply single_le_sum _ (Sym2.mem_toFinset.mpr hj)
    intro k hk
    split <;> norm_num
  simpa [adj] using g

lemma feeBound {w : Flow n} (g : w.good G A L) (J : Finset (Fin n)) (e : Sym2 (Fin n)) :
    fee G e w - privateZ J w + (if w.i ∈ J ∧ w.j ∈ J then pay G e w else 0) ≤
      visit G e w.i * w.u + visit G e w.j * w.v := by
  obtain ⟨_,_,z,f,u,v,_⟩ := g
  have i := visitNN G e w.i
  have j := visitNN G e w.j
  have ih := mul_nonneg i (z.trans u)
  have jh := mul_le_mul_of_nonneg_left v j
  have zh := mul_nonneg j z
  unfold fee privateZ pay
  by_cases k : w.i ∈ J ∧ w.j ∈ J
  · rw [if_pos k,if_pos k]
    split <;> linarith
  rw [if_neg k,if_neg k]
  split
  · rename_i h
    obtain ⟨a,ha,hit⟩ := h
    rcases Sym2.mem_iff.mp ha with rfl|rfl
    · linarith only [jh,zh,u,mul_le_mul_of_nonneg_right (visitHit hit) (z.trans u)]
    · linarith only [ih,jh,mul_le_mul_of_nonneg_right (visitHit hit) z]
  · linarith only [jh,zh,ih]

lemma capacity (G : SimpleGraph (Fin n))
    (cap : ∀ i, (∑ t, (r t).atV i) ≤ 1) (he : e ∈ edges G) :
    (∑ t, (visit G e (r t).i * (r t).u + visit G e (r t).j * (r t).v)) ≤
      2 * (degreeBound G : ℝ) := by
  have total (i) : (∑ t, (r t).atV i) ≤ 1 := cap i
  have one (j : Fin n) :
      (∑ t, ((if G.Adj (r t).i j then (1:ℝ) else 0) * (r t).u +
        (if G.Adj (r t).j j then (1:ℝ) else 0) * (r t).v)) ≤ degreeBound G := by
    have d : degreeBound G = G.maxDegree := by unfold degreeBound; congr 1
    calc
      _ = ∑ i ∈ G.neighborFinset j, ∑ t, (r t).atV i := by
        rw [sum_comm]
        apply sum_congr rfl
        intro t _
        simp [Flow.atV,sum_add_distrib,SimpleGraph.adj_comm (v:=j),ite_mul]
      _ ≤ ∑ _i ∈ G.neighborFinset j, (1:ℝ) := sum_le_sum fun i _ => total i
      _ ≤ _ := by
        rw [d]
        simpa using (show (G.degree j : ℝ) ≤ G.maxDegree by exact_mod_cast G.degree_le_maxDegree j)
  have g := sum_le_sum (s:=e.toFinset) (fun j _ => one j)
  rw [sum_const,nsmul_eq_mul,Sym2.card_toFinset_of_not_isDiag _
    (G.not_isDiag_of_mem_edgeFinset (by simpa [edges] using he : e ∈ G.edgeFinset)),
    Nat.cast_ofNat,sum_comm] at g
  unfold visit
  simp_rw [sum_mul,← sum_add_distrib]
  exact g

end
end IM


namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {R : Type} [Fintype R] {r : R → Flow n} {L : Fin n → ℝ}
    {e f : Sym2 (Fin n)}

def missed (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (M : Finset (Sym2 (Fin n)))
    (L : Fin n → ℝ) :=
  (free G A M).filter (lowSet G A L)

lemma freeStable (hm : Best G (inside G A) M) : stable G (free G A M) := by
  intro i hi j hj adj
  obtain ⟨ia,fi⟩ := memFree.mp hi
  obtain ⟨ja,fj⟩ := memFree.mp hj
  obtain ⟨e,he,k,hk,j⟩ := blocks hm adj (pairIn.mpr ⟨adj,ia,ja⟩)
  exact j.elim (fi e he k hk) (fj e he k hk)

lemma countZ (hm : Best G (inside G A) M) {w : Flow n} (g : w.good G A L) :
    2*w.z ≤ ∑ e ∈ M, ((if cross G s(w.i,w.j) e then w.z else 0) +
      privateZ (free G A (M.erase e)) w) := by
  let c (e) := (if cross G s(w.i,w.j) e then w.z else 0) +
      privateZ (free G A (M.erase e)) w
  have z := g.2.2.1
  have nn (e) (_ : e ∈ M) : 0 ≤ c e := by
    unfold c privateZ
    split_ifs <;> linarith
  have pos (e) (h : cross G s(w.i,w.j) e) : w.z ≤ c e := by
    unfold c privateZ
    rw [if_pos h]
    split <;> linarith
  obtain ⟨e,he,h⟩ := blocked hm g.1
  by_cases u : ∀ f ∈ M.erase e, ¬ cross G s(w.i,w.j) f
  · have j := pairIn.mp (inFree.mpr ⟨g.1,u⟩)
    have k := single_le_sum nn he
    have eq : c e = w.z + w.z := by
      unfold c privateZ
      rw [if_pos h,if_pos j.2]
    exact (by linarith only [eq] : 2*w.z ≤ c e).trans k
  · push Not at u
    obtain ⟨f,hf,v⟩ := u
    have k := single_le_sum (s:=M.erase e) (f:=c)
      (fun i hi => nn i (mem_erase.mp hi).2) hf
    change 2*w.z ≤ ∑ e ∈ M, c e
    linarith only [k,pos f v,pos e h,sum_erase_add M c he]

lemma countF (_hm : Best G (inside G A) M)
    {w : Flow n} (g : w.good G A L) :
    w.f ≤ (∑ e ∈ M, visit G e w.j*w.f) + ∑ i ∈ missed G A M L, w.atV i := by
  have h := g.2.2
  have nn (i) : 0 ≤ w.atV i := by
    unfold Flow.atV
    split_ifs <;> linarith [h.1,h.2.1,h.2.2.1,h.2.2.2.1]
  have np (e) (_ : e ∈ M) := mul_nonneg (visitNN G e w.j) h.2.1
  by_cases hit : ∃ e ∈ M, sees G e w.j
  · obtain ⟨e,he,u⟩ := hit
    have j := single_le_sum np he
    exact (show w.f ≤ visit G e w.j*w.f by
      linarith only [mul_le_mul_of_nonneg_right (visitHit u) h.2.1]).trans
        (j.trans (le_add_of_nonneg_right (sum_nonneg fun i _ => nn i)))
  have off : ∀ e ∈ M, ∀ i ∈ e, ¬ G.Adj w.j i := by
    intro e he i hi a
    exact hit ⟨e,he,i,hi,a⟩
  apply le_trans _ (le_add_of_nonneg_left (sum_nonneg np))
  by_cases big : 1.003 < L w.i + L w.j
  · obtain ⟨ij,ia,ja⟩ := pairIn.mp g.1
    have high : 0.50075 < L w.i := by linarith only [big,g.2.1]
    have m : w.j ∈ missed G A M L :=
      mem_filter.mpr ⟨memFree.mpr ⟨ja,off⟩,ja,w.i,ia,ij,high,big⟩
    apply le_trans _ (single_le_sum (fun i _ => nn i) m)
    unfold Flow.atV
    rw [if_pos rfl]
    split <;> linarith [h.1,h.2.2.1,h.2.2.2.1]
  · rw [(h.2.2.2.2 (le_of_not_gt big)).1]
    exact sum_nonneg fun i _ => nn i

lemma count (hm : Best G (inside G A) M)
    (good : ∀ t, (r t).good G A L) (cap : ∀ i, (∑ t, (r t).atV i) ≤ 1) :
    (∑ t, (2*(r t).z+(r t).f)) ≤
      (∑ e ∈ M, ((∑ t, fee G e (r t)) +
        ∑ t, privateZ (free G A (M.erase e)) (r t))) + (missed G A M L).card := by
  let B := missed G A M L
  have b : (∑ i ∈ B, ∑ t, (r t).atV i) ≤ (B.card : ℝ) := by
    simpa using sum_le_sum (s:=B) (fun i _ => cap i)
  apply le_trans _ (add_le_add le_rfl b)
  simp_rw [← sum_add_distrib]
  rw [sum_comm (s:=M),sum_comm (s:=B),← sum_add_distrib]
  apply sum_le_sum
  intro t _
  have f := countF hm (good t)
  have z := countZ hm (good t)
  unfold fee
  simp_rw [sum_add_distrib] at z ⊢
  unfold B
  linarith only [f,z]

end
end IM



namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {R : Type} [Fintype R] {r : R → Flow n} {L : Fin n → ℝ}
    {e f : Sym2 (Fin n)}

def Witness : Prop := ∀ {n : ℕ} (G : SimpleGraph (Fin n)) (x : Sym2 (Fin n) → ℝ),
    feasible G x → ∀ A J, J ⊆ A → separated G J (star (inside G A) x) →
    one G J → (inside G J).Nonempty →
    ∀ {R : Type} (T : Finset R) (r : R → Flow n),
      (∀ t ∈ T, (r t).good G J (star (inside G A) x)) →
      (∀ i, (∑ t ∈ T, (r t).atV i) ≤ 1) →
      ∃ e ∈ inside G J, 2 * (∑ t ∈ T, (r t).z) ≤ (∑ t ∈ T, pay G e (r t)) + 445656

lemma feeLocal (wit : Witness) (hx : feasible G x) (A : Finset (Fin n)) (sub : B ⊆ A)
    (sep : separated G B (star (inside G A) x))
    (hm : Best G (inside G B) M) (he : e ∈ M)
    (good : ∀ t, (r t).good G B (star (inside G A) x))
    (cap : ∀ i, (∑ t, (r t).atV i) ≤ 1)
    (least : ∀ f ∈ inside G (free G B (M.erase e)),
      (∑ t, fee G e (r t)) ≤ ∑ t, fee G f (r t)) :
    (∑ t, fee G e (r t)) + (∑ t, privateZ (free G B (M.erase e)) (r t)) ≤
      2 * (degreeBound G : ℝ) + 445656 := by
  let J := free G B (M.erase e)
  let T := univ.filter fun t => (r t).i ∈ J ∧ (r t).j ∈ J
  have js : J ⊆ B := fun i hi => (memFree.mp hi).1
  have g : ∀ t ∈ T, (r t).good G J (star (inside G A) x) := by
    intro t ht
    exact ⟨pairIn.mpr ⟨(pairIn.mp (good t).1).1,(mem_filter.mp ht).2⟩,(good t).2⟩
  have fit (i) : (∑ t ∈ T, (r t).atV i) ≤ 1 := by
    apply le_trans _ (cap i)
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro t _ _
    obtain ⟨_,_,a,b,c,d,_⟩ := good t
    unfold Flow.atV
    split_ifs <;> linarith
  obtain ⟨f,hf,w⟩ := wit G x hx A J (js.trans sub) (fun i hi j hj => sep i (js hi) j (js hj))
    (privateOne hm he) ⟨e,privateSelf hm he⟩ T r g fit
  have b := (sum_le_sum (s:=univ) (fun t _ => feeBound (good t) J f)).trans
    (capacity G cap (memIn.mp hf).1)
  have m := least f hf
  unfold T at w
  rw [sum_filter,sum_filter] at w
  rw [sum_add_distrib,sum_sub_distrib] at b
  change (∑ t, fee G e (r t)) + (∑ t, privateZ J (r t)) ≤ _
  unfold privateZ at b ⊢
  linarith only [m,b,w]

theorem pack_of_witness (wit : Witness) : PackBound := by
  intro n G inst x hx A F sub cap sep M hm P ps pi R instR r good fit
  let B := free G F P
  have bf : B ⊆ F := fun _ h => (memFree.mp h).1
  have sb : separated G B (star (inside G A) x) :=
    fun i hi j hj => sep i (bf hi) j (bf hj)
  obtain ⟨N,hn,least⟩ := optimal G B (fun e => ∑ t, fee G e (r t))
  obtain ⟨su,iu,d⟩ := joinIM ps pi hn.1 hn.2.1
  have sz := hm.2.2 _ su iu
  rw [card_union_of_disjoint d] at sz
  have bound : (P.card : ℝ)+N.card ≤ M.card := by exact_mod_cast sz
  have few : (missed G B N (star (inside G A) x)).card ≤ 222778*M.card := by
    apply lowCap hx A sb (fun U us ui => hm.2.2 _ (us.trans (monoIn bf)) ui)
    · intro i hi j hj
      exact freeStable hn i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
    · exact fun _ h => (mem_filter.mp h).2
  have b := sum_le_sum (s:=N) (fun e he =>
    feeLocal wit hx A (bf.trans sub) sb hn he good fit (least e he))
  rw [sum_const,nsmul_eq_mul] at b
  have u := count hn good fit
  have c : ((missed G B N (star (inside G A) x)).card : ℝ) ≤ 222778*M.card := by
    exact_mod_cast few
  linarith only [u,b,c,bound,Nat.cast_nonneg (α:=ℝ) P.card,Nat.cast_nonneg (α:=ℝ) M.card,
    mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) (degreeBound G))]

theorem h2_of_witness (wit : Witness) : OMA.R_arxiv_1812_05930_R1.H2 :=
  h2_of_pack (pack_of_witness wit)

end
end IM

-- Private source: imProfiles
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {C J : Finset (Fin n)} {i j k u v w y z : Fin n}

/- Structural proof after Chung, Gyárfás, Tuza and Trotter.
   The maximum-clique exchange uses Referee §2, the stronger alternatives
   are from Cover §1 and Sharp/Input. -/
def Live (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) : Prop :=
  ∀ i ∈ J, ∃ j ∈ J, G.Adj i j

def contacts (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (i : Fin n) :=
  C.filter (fun j => G.Adj i j)

def Clique (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) :=
  ∀ i ∈ C, ∀ j ∈ C, i ≠ j → G.Adj i j

def Dom (G : SimpleGraph (Fin n)) (J C : Finset (Fin n)) :=
  ∀ i ∈ J, ∃ j ∈ C, G.Adj i j

def Sane (G : SimpleGraph (Fin n)) (J C : Finset (Fin n)) :=
  C ⊆ J ∧ Clique G C ∧ Dom G J C

def Balanced (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) :=
  ∃ C, Sane G J C ∧ 2 ≤ C.card ∧
    ∀ a ∈ J, ∀ b ∈ J, G.Adj a b →
      C.card ≤ (contacts G C a).card + (contacts G C b).card

def Ring5 (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) (c : Fin 5 → Fin n) :=
  (∀ i, c i ∈ J) ∧ (∀ i, G.Adj (c i) (c (i+1))) ∧ (∀ i, ¬ G.Adj (c i) (c (i+2))) ∧
  ∀ u ∈ J, ∃ i, G.Adj u (c i)

def Cycle (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) :=
  ∃ c, Ring5 G J c

def Prism (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) :=
  ∃ c d : Fin 3 → Fin n, (∀ i, s(c i,d i) ∈ inside G J) ∧
    ∀ u ∈ J, (3:ℝ) ≤ ∑ i, visit G s(c i,d i) u

lemma meet (h : one G J) (ia : i ∈ J) (ja : j ∈ J) (ij : G.Adj i j)
    (ua : u ∈ J) (va : v ∈ J) (uv : G.Adj u v) :
    G.Adj i u ∨ G.Adj i v ∨ G.Adj j u ∨ G.Adj j v := by
  obtain ⟨x,hx,y,hy,xy⟩ := privateCross h (pairIn.mpr ⟨ij,ia,ja⟩) (pairIn.mpr ⟨uv,ua,va⟩)
  rcases Sym2.mem_iff.mp hx with rfl|rfl <;> rcases Sym2.mem_iff.mp hy with rfl|rfl <;> tauto

lemma missOne (h : one G J) (sub : C ⊆ J) (cl : Clique G C)
    (ia : i ∈ J) (ja : j ∈ J) (ij : G.Adj i j)
    (uC : u ∈ C) (iu : ¬ G.Adj i u) (ju : ¬ G.Adj j u)
    (vC : v ∈ C) (iv : ¬ G.Adj i v) (jv : ¬ G.Adj j v) : u = v := by
  by_contra ne
  exact (meet h ia ja ij (sub uC) (sub vC) (cl _ uC _ vC ne)).elim iu
    (fun g => g.elim iv (fun k => k.elim ju jv))

lemma pairDom (sub : C ⊆ J) (ic : i ∈ C) (jc : j ∈ C) (ij : G.Adj i j)
    (h : ∀ u ∈ J, G.Adj u i ∨ G.Adj u j) : Balanced G J := by
  have ci : ({i,j} : Finset _) ⊆ J := insert_subset (sub ic) (singleton_subset_iff.mpr (sub jc))
  have card : ({i,j} : Finset _).card = 2 := by simp [ij.ne]
  have pos (u) (hu : u ∈ J) : 1 ≤ (contacts G {i,j} u).card := by
    apply card_pos.mpr
    rcases h u hu with g|g
    · exact ⟨i,mem_filter.mpr ⟨by simp,g⟩⟩
    · exact ⟨j,mem_filter.mpr ⟨by simp,g⟩⟩
  refine ⟨{i,j},⟨ci,?_,?_⟩,card.ge,?_⟩
  · intro a ha b hb ne
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | exact ij | exact ij.symm
  · intro a ha
    simpa using h a ha
  · intro a ha b hb _
    rw [card]
    exact Nat.add_le_add (pos _ ha) (pos _ hb)

lemma ring5 {a b c d e : Fin n}
    (aJ : a ∈ J) (bJ : b ∈ J) (cJ : c ∈ J) (dJ : d ∈ J) (eJ : e ∈ J)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e) (ea : G.Adj e a)
    (ac : ¬ G.Adj a c) (bd : ¬ G.Adj b d) (ce : ¬ G.Adj c e)
    (da : ¬ G.Adj d a) (eb : ¬ G.Adj e b)
    (dom : ∀ u ∈ J, G.Adj u a ∨ G.Adj u b ∨ G.Adj u c ∨ G.Adj u d ∨ G.Adj u e) :
    Cycle G J := by
  let f : Fin 5 → Fin n := fun i =>
    if i = 0 then a else if i = 1 then b else if i = 2 then c else if i = 3 then d else e
  refine ⟨f,?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> first | exact aJ | exact bJ | exact cJ | exact dJ | exact eJ
  · intro i; fin_cases i <;> first | exact ab | exact bc | exact cd | exact de | exact ea
  · intro i; fin_cases i <;> first | exact ac | exact bd | exact ce | exact da | exact eb
  · intro u hu
    rcases dom u hu with g|g|g|g|g
    · exact ⟨0,g⟩
    · exact ⟨1,g⟩
    · exact ⟨2,g⟩
    · exact ⟨3,g⟩
    · exact ⟨4,g⟩

end
end IM

-- Private source: imMaximum
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {C J : Finset (Fin n)} {i j k u v w y z : Fin n}

lemma cliqueInsert (cl : Clique G C) (h : ∀ i ∈ C, G.Adj a i) :
    Clique G (insert a C) := by
  intro i hi j hj ne
  rcases mem_insert.mp hi with rfl|u <;> rcases mem_insert.mp hj with rfl|v
  · contradiction
  · exact h _ v
  · exact (h _ u).symm
  · exact cl _ u _ v ne

lemma cliqueTwo (ab : G.Adj a b) : Clique G {a,b} := by
  apply cliqueInsert
  · intro i hi j hj
    simp only [mem_singleton] at hi hj
    exact fun ne => (ne (hi.trans hj.symm)).elim
  · simpa

lemma noTri (maxC : ∀ C, C ⊆ J → Clique G C → C.card ≤ 2)
    (ia : i ∈ J) (ja : j ∈ J) (ka : k ∈ J) (ij : G.Adj i j)
    (ki : G.Adj k i) (kj : G.Adj k j) : False := by
  have g := maxC {k,i,j} (insert_subset ka (insert_subset ia (singleton_subset_iff.mpr ja)))
    (cliqueInsert (cliqueTwo ij) (by simp [ki,kj]))
  simp [ij.ne,ki.ne,kj.ne] at g

set_option maxHeartbeats 800000 in
lemma initialClique (h : one G J) (live : Live G J) (ne : (inside G J).Nonempty) :
    Cycle G J ∨ ∃ C, Sane G J C ∧ 2 ≤ C.card := by
  classical
  let S := J.powerset.filter (Clique G)
  have mem (C) : C ∈ S ↔ C ⊆ J ∧ Clique G C := by simp [S]
  have start : ∃ C ∈ S, C.card = 2 := by
    obtain ⟨e,he⟩ := ne
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨ij,ia,ja⟩ := pairIn.mp he
      exact ⟨{i,j},(mem _).mpr ⟨insert_subset ia (singleton_subset_iff.mpr ja),cliqueTwo ij⟩,
        by simp [ij.ne]⟩
  obtain ⟨D,hd,d⟩ := start
  obtain ⟨K,hk,top⟩ := S.exists_max_image Finset.card ⟨_,hd⟩
  let T := S.filter fun C => C.card = K.card
  let hood (C : Finset (Fin n)) := J.filter fun i => ∃ j ∈ C, G.Adj i j
  obtain ⟨C,hc,best⟩ := T.exists_max_image (fun C => (hood C).card)
    ⟨K,mem_filter.mpr ⟨hk,rfl⟩⟩
  obtain ⟨cs,eq⟩ := mem_filter.mp hc
  obtain ⟨sub,cl⟩ := (mem C).mp cs
  have big : 2 ≤ C.card := by rw [eq,← d]; exact top _ hd
  by_cases dom : Dom G J C
  · exact .inr ⟨C,⟨sub,cl,dom⟩,big⟩
  left
  unfold Dom at dom
  push Not at dom
  obtain ⟨z,zj,miss⟩ := dom
  obtain ⟨y,yj,zy⟩ := live z zj
  have out : y ∉ C := fun hy => miss y hy zy
  have fail : ¬ ∀ i ∈ C, G.Adj y i := by
    intro all
    have g := top _ ((mem _).mpr ⟨insert_subset yj sub,cliqueInsert cl all⟩)
    rw [card_insert_of_notMem out] at g
    omega
  push Not at fail
  obtain ⟨c,cc,yc⟩ := fail
  let U := C.erase c
  have su : U ⊆ C := erase_subset ..
  have uc : U.card+1 = C.card := card_erase_add_one cc
  have full (i) (hi : i ∈ U) : G.Adj y i := by
    by_contra no
    exact (mem_erase.mp hi).1 (missOne h sub cl zj yj zy (su hi) (miss _ (su hi))
      no cc (miss _ cc) yc)
  have ht : insert y U ∈ T := by
    apply mem_filter.mpr
    refine ⟨(mem _).mpr ⟨insert_subset yj (su.trans sub),cliqueInsert
      (fun i hi j hj => cl i (su hi) j (su hj)) full⟩,?_⟩
    rw [card_insert_of_notMem (fun hy => out (su hy)),uc,eq]
  have lost : ¬ hood C ⊆ hood (insert y U) := by
    intro inc
    have g := best _ ht
    have zz : z ∉ hood C := fun t => by
      obtain ⟨i,hi,zi⟩ := (mem_filter.mp t).2
      exact miss i hi zi
    have zz' : z ∈ hood (insert y U) := mem_filter.mpr ⟨zj,y,mem_insert_self ..,zy⟩
    have t := card_le_card (insert_subset zz' inc)
    rw [card_insert_of_notMem zz] at t
    omega
  obtain ⟨w,hw,hn⟩ := not_subset.mp lost
  obtain ⟨wj,i,ic,wi⟩ := mem_filter.mp hw
  have nope (j) (hj : j ∈ insert y U) : ¬ G.Adj w j := fun t =>
    hn (mem_filter.mpr ⟨wj,j,hj,t⟩)
  have ci : i = c := by
    by_contra e
    exact nope i (mem_insert_of_mem (mem_erase.mpr ⟨e,ic⟩)) wi
  subst i
  have wy := nope y (mem_insert_self ..)
  have wz : G.Adj w z := by
    have q := meet h wj (sub cc) wi zj yj zy
    exact q.resolve_right (fun g => g.elim wy (fun l =>
      l.elim (fun a => miss c cc a.symm) (fun a => yc a.symm)))
  have uw (i) (hi : i ∈ U) := nope i (mem_insert_of_mem hi)
  have single : U.card ≤ 1 := card_le_one_iff.mpr fun hi hj =>
    missOne h sub cl wj zj wz (su hi) (uw _ hi) (miss _ (su hi))
      (su hj) (uw _ hj) (miss _ (su hj))
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < U.card)
  have maxC (Q) (q : Q ⊆ J) (g : Clique G Q) : Q.card ≤ 2 :=
    (top Q ((mem Q).mpr ⟨q,g⟩)).trans (by omega)
  have bj := sub (su hb)
  have cj := sub cc
  have cb := cl _ cc _ (su hb) (mem_erase.mp hb).1.symm
  have by' := (full b hb).symm
  apply ring5 cj bj yj zj wj cb by' zy.symm wz.symm wi
    (fun g => yc g.symm) (fun g => miss b (su hb) g.symm)
    (fun g => wy g.symm) (miss c cc) (uw b hb)
  intro a aj
  by_contra! no
  obtain ⟨u,uj,au⟩ := live a aj
  obtain ⟨nc,nb,ny,nz,nw⟩ := no
  have cover {p q} (pj : p ∈ J) (qj : q ∈ J) (pq : G.Adj p q)
      (np : ¬ G.Adj a p) (nq : ¬ G.Adj a q) : G.Adj u p ∨ G.Adj u q :=
    ((meet h aj uj au pj qj pq).resolve_left np).resolve_left nq
  rcases cover cj bj cb nc nb with l|l
  · have m := (cover bj yj by' nb ny).resolve_left (noTri maxC cj bj uj cb l)
    have r := (cover zj wj wz.symm nz nw).resolve_left (noTri maxC yj zj uj zy.symm m)
    exact noTri maxC wj cj uj wi r l
  · have m := (cover yj zj zy.symm ny nz).resolve_left (noTri maxC bj yj uj by' l)
    have r := (cover wj cj wi nw nc).resolve_left (noTri maxC zj wj uj wz.symm m)
    exact noTri maxC cj bj uj cb r l

end
end IM

-- Private source: imBig
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {C J : Finset (Fin n)} {i j k u v w y z : Fin n}

def MinDom (G : SimpleGraph (Fin n)) (J C : Finset (Fin n)) :=
  Sane G J C ∧ 2 ≤ C.card ∧ ∀ D, Sane G J D → 2 ≤ D.card → C.card ≤ D.card

lemma privateNbr (m : MinDom G J C) (big : 3 ≤ C.card) (ic : i ∈ C) :
    ∃ a ∈ J, G.Adj a i ∧ ∀ j ∈ C, j ≠ i → ¬ G.Adj a j := by
  have eq := card_erase_add_one ic
  by_contra! h
  have s : C.erase i ⊆ C := erase_subset ..
  have d : Dom G J (C.erase i) := by
    intro x hx
    obtain ⟨j,hj,g⟩ := m.1.2.2 x hx
    by_cases ne : j = i
    · subst j
      obtain ⟨k,hk,kn,u⟩ := h x hx g
      exact ⟨k,mem_erase.mpr ⟨kn,hk⟩,u⟩
    exact ⟨j,mem_erase.mpr ⟨ne,hj⟩,g⟩
  have b := m.2.2 (C.erase i) ⟨s.trans m.1.1,
    fun a ha b hb => m.1.2.1 a (s ha) b (s hb),d⟩ (by omega)
  omega

lemma contactPos (d : Dom G J C) (ij : i ∈ J) : 1 ≤ (contacts G C i).card := by
  obtain ⟨x,hx,a⟩ := d i ij
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,a⟩⟩

lemma missing (bad : (contacts G C a).card + (contacts G C b).card < C.card) :
    ∃ i ∈ C, ¬ G.Adj a i ∧ ¬ G.Adj b i := by
  by_contra! h
  have s : C ⊆ contacts G C a ∪ contacts G C b := by
    intro i hi
    by_cases g : G.Adj a i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,g⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hi,h i hi g⟩)
  exact bad.not_ge ((card_le_card s).trans (card_union_le ..))

set_option maxHeartbeats 800000 in
lemma manyContacts (h : one G J) (m : MinDom G J C) (big : 4 ≤ C.card)
    (ic : i ∈ C) (aj : a ∈ J) (bj : b ∈ J) (ab : G.Adj a b)
    (bi : ¬ G.Adj b i) (sole : ∀ j ∈ C, j ≠ i → ¬ G.Adj a j) :
    C.card ≤ (contacts G C b).card + 1 := by
  by_contra! bad
  obtain ⟨sub,cl,dom⟩ := m.1
  have sz := card_erase_add_one ic
  have out : ¬ C.erase i ⊆ contacts G C b := fun u => by
    have := card_le_card u
    omega
  obtain ⟨j,ej,no⟩ := not_subset.mp out
  obtain ⟨ji,jc⟩ := mem_erase.mp ej
  have jb : ¬ G.Adj b j := fun g => no (mem_filter.mpr ⟨jc,g⟩)
  let D := (C.erase i).erase j
  have size := card_erase_add_one ej
  have ds : 2 ≤ D.card := by unfold D; omega
  have subD : D ⊆ C := (erase_subset ..).trans (erase_subset ..)
  have ni (u) (hu : u ∈ D) := (mem_erase.mp (mem_erase.mp hu).2).1
  have nj (u) (hu : u ∈ D) := (mem_erase.mp hu).1
  have full (u) (hu : u ∈ D) : G.Adj b u := by
    by_contra g
    exact nj u hu (missOne h sub cl aj bj ab (subD hu) (sole _ (subD hu) (ni _ hu)) g
      jc (sole _ jc ji) jb)
  have avoid {u v} (uj : u ∈ J) (vj : v ∈ J)
      (un : ∀ k ∈ D, ¬ G.Adj u k) (vn : ∀ k ∈ D, ¬ G.Adj v k) : ¬ G.Adj u v := by
    intro uv
    have s : D.card ≤ 1 := card_le_one_iff.mpr fun hk hl =>
      missOne h sub cl uj vj uv (subD hk) (un _ hk) (vn _ hk) (subD hl) (un _ hl) (vn _ hl)
    omega
  have an (k) (hk : k ∈ D) := sole k (subD hk) (ni _ hk)
  obtain ⟨w,wj,wc,only⟩ := privateNbr m (by omega) jc
  have wn (k) (hk : k ∈ D) := only k (subD hk) (nj _ hk)
  have bw := ((meet h aj bj ab wj (sub jc) wc).resolve_left (avoid aj wj an wn)).resolve_left
    (sole j jc ji) |>.resolve_right jb
  have d : Dom G J (insert b D) := by
    intro x xj
    by_contra! ng
    have xb := ng b (mem_insert_self ..)
    have xn (k) (hk : k ∈ D) := ng k (mem_insert_of_mem hk)
    obtain ⟨k,kc,xk⟩ := dom x xj
    by_cases ki : k = i
    · subst k
      exact ((meet h xj (sub ic) xk bj wj bw).resolve_left xb).elim (avoid xj wj xn wn)
        (fun g => g.elim (fun q => bi q.symm) (fun q => only i ic ji.symm q.symm))
    by_cases kj : k = j
    · subst k
      exact ((meet h xj (sub jc) xk bj aj ab.symm).resolve_left xb).elim (avoid xj aj xn an)
        (fun g => g.elim (fun q => jb q.symm) (fun q => sole j jc ji q.symm))
    exact xn k (mem_erase.mpr ⟨kj,mem_erase.mpr ⟨ki,kc⟩⟩) xk
  have szD : D.card+1 = (C.erase i).card := size
  have lt := card_le_card (subset_insert b D)
  have low := m.2.2 _ ⟨insert_subset bj (subD.trans sub),
    cliqueInsert (fun p hp q hq => cl p (subD hp) q (subD hq)) full,d⟩ (ds.trans lt)
  have := card_insert_le b D
  omega

lemma bigBalanced (h : one G J) (m : MinDom G J C) (big : 4 ≤ C.card) :
    Balanced G J := by
  refine ⟨C,m.1,m.2.1,?_⟩
  intro a aj b bj ab
  by_contra! bad
  obtain ⟨i,ic,ai,bi⟩ := missing bad
  obtain ⟨w,wj,wi,only⟩ := privateNbr m (by omega) ic
  rcases meet h aj bj ab wj (m.1.1 ic) wi with aw|a'|bw|b'
  · have u := manyContacts h m big ic wj aj aw.symm ai only
    have v := contactPos m.1.2.2 bj
    omega
  · exact ai a'
  · have u := manyContacts h m big ic wj bj bw.symm bi only
    have v := contactPos m.1.2.2 aj
    omega
  · exact bi b'

end
end IM

-- Private source: imTriangle
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {C J : Finset (Fin n)} {i j k u v w y z : Fin n}

variable {c d : Fin n}

structure Tri (G : SimpleGraph (Fin n)) (J C : Finset (Fin n)) (a b c : Fin n) : Prop where
  aj : a ∈ J
  bj : b ∈ J
  cj : c ∈ J
  ab : G.Adj a b
  bc : G.Adj b c
  ca : G.Adj c a
  eq : C = {a,b,c}
  dom : ∀ i ∈ J, G.Adj i a ∨ G.Adj i b ∨ G.Adj i c

lemma Tri.rot (t : Tri G J C a b c) : Tri G J C b c a :=
  ⟨t.bj,t.cj,t.aj,t.bc,t.ca,t.ab,by rw [t.eq]; ext; simp; tauto,fun i hi => by
    have := t.dom i hi; tauto⟩

lemma Tri.flip (t : Tri G J C a b c) : Tri G J C b a c :=
  ⟨t.bj,t.aj,t.cj,t.ab.symm,t.ca.symm,t.bc.symm,by rw [t.eq]; ext; simp; tauto,fun i hi => by
    have := t.dom i hi; tauto⟩

def Solo (G : SimpleGraph (Fin n)) (J C : Finset (Fin n)) (a w : Fin n) :=
  w ∈ J ∧ G.Adj w a ∧ ∀ i ∈ C, i ≠ a → ¬ G.Adj w i

lemma solo (t : Tri G J C a b c) (h : Solo G J C a w) : ¬ G.Adj w b :=
  h.2.2 _ (by simp [t.eq]) t.ab.ne.symm

lemma soloOf (t : Tri G J C a b c) (wj : w ∈ J) (wb : ¬ G.Adj w b) (wc : ¬ G.Adj w c) :
    Solo G J C a w := by
  refine ⟨wj,(t.dom w wj).resolve_right (fun v => v.elim wb wc),?_⟩
  intro i hi ne
  simp only [t.eq,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl <;> first | contradiction | assumption

def Full (G : SimpleGraph (Fin n)) (J C : Finset (Fin n)) (u a : Fin n) :=
  ∀ i, Solo G J C a i → G.Adj u i

lemma thirdSide (h : one G J) (nc : ¬ Cycle G J) (t : Tri G J C a b c)
    (s : Solo G J C a u) (r : Solo G J C b v) (uv : G.Adj u v) :
    Full G J C u c ∨ Full G J C v c := by
  by_contra! no
  obtain ⟨m,n⟩ := no
  unfold Full at m n
  push Not at m n
  obtain ⟨d,dc,ud⟩ := m
  obtain ⟨w,wc,vw⟩ := n
  have uc := solo t.rot.rot.flip s
  have vc := solo t.rot r
  have pick (i) (p : Solo G J C c i) : G.Adj u i ∨ G.Adj v i := by
    have f := meet h s.1 r.1 uv p.1 t.cj p.2.1
    tauto
  have vd := (pick d dc).resolve_left ud
  have uw := (pick w wc).resolve_right vw
  have dw : ¬ G.Adj d w := by
    intro g
    have z := meet h dc.1 wc.1 g t.aj t.bj t.ab
    have := solo t.rot.rot dc
    have := solo t.rot.flip dc
    have := solo t.rot.rot wc
    have := solo t.rot.flip wc
    tauto
  apply nc
  apply ring5 s.1 r.1 dc.1 t.cj wc.1 uv vd dc.2.1 wc.2.1.symm uw.symm
    ud vc dw (fun g => uc g.symm) (fun g => vw g.symm)
  intro i hi
  rcases t.dom i hi with ia|ib|ic
  · have g := meet h hi t.aj ia r.1 dc.1 vd
    have x : ¬ G.Adj a v := fun q => solo t.flip r q.symm
    have y : ¬ G.Adj a d := fun q => solo t.rot.rot dc q.symm
    tauto
  · have g := meet h hi t.bj ib s.1 wc.1 uw
    have x : ¬ G.Adj b u := fun q => solo t s q.symm
    have y : ¬ G.Adj b w := fun q => solo t.rot.flip wc q.symm
    tauto
  · tauto

def Hub (G : SimpleGraph (Fin n)) (J C : Finset (Fin n)) :=
  ∃ a b c w, Tri G J C a b c ∧ Solo G J C c w ∧ Full G J C w a ∧ Full G J C w b

lemma hubFrom (h : one G J) (nc : ¬ Cycle G J) (t : Tri G J C a b c)
    (s : Solo G J C a u) (p : Solo G J C c w) (uc : Full G J C u c) : Hub G J C := by
  by_cases ub : Full G J C u b
  · exact ⟨b,c,a,u,t.rot,s,ub,uc⟩
  unfold Full at ub
  push Not at ub
  obtain ⟨y,yb,uy⟩ := ub
  have wb := (thirdSide h nc t.rot.rot.flip s p (uc w p)).resolve_left (fun f => uy (f y yb))
  have wa := (thirdSide h nc t.rot.flip p yb (wb y yb)).resolve_right
    (fun f => uy (f u s).symm)
  exact ⟨a,b,c,w,t,p,wa,wb⟩

end
end IM

-- Private source: imTriple
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {C J : Finset (Fin n)} {i j k u v w y z : Fin n}

variable {c d : Fin n}

lemma hubSees (h : one G J) (t : Tri G J C a b c)
    (wc : Solo G J C c w) (wa : Full G J C w a) (wb : Full G J C w b)
    (zj : z ∈ J) (nw : ¬ G.Adj z w) (nc : ¬ G.Adj z c) :
    G.Adj z b ∧ Full G J C z a := by
  have zb : G.Adj z b := by
    by_contra q
    exact nw (wa z (soloOf t zj q nc)).symm
  refine ⟨zb,?_⟩
  intro i ia
  have g := meet h zj t.bj zb wc.1 ia.1 (wa i ia)
  have x : ¬ G.Adj b w := fun p => solo t.rot.flip wc p.symm
  have y : ¬ G.Adj b i := fun p => solo t ia p.symm
  tauto

lemma allHub (h : one G J) (no : ¬ Cycle G J) (t : Tri G J C a b c)
    (wc : Solo G J C c w) (wa : Full G J C w a) (wb : Full G J C w b)
    (zj : z ∈ J) (nw : ¬ G.Adj z w) (nc : ¬ G.Adj z c) :
    ∀ d, Solo G J C c d → Full G J C d a := by
  intro d dc i ia
  by_contra di
  have zi := (hubSees h t wc wa wb zj nw nc).2 i ia
  have ic := solo t.rot.rot.flip ia
  have zd := ((meet h zj ia.1 zi t.cj dc.1 dc.2.1.symm).resolve_left nc).resolve_right
    (fun p => p.elim ic (fun q => di q.symm))
  have wd : ¬ G.Adj w d := by
    intro g
    have q := meet h wc.1 dc.1 g t.aj t.bj t.ab
    exact q.elim (solo t.rot.rot wc) (fun v => v.elim (solo t.rot.flip wc)
      (fun r => r.elim (solo t.rot.rot dc) (solo t.rot.flip dc)))
  apply no
  apply ring5 wc.1 t.cj dc.1 zj ia.1 wc.2.1 dc.2.1.symm zd.symm zi (wa i ia).symm
    wd (fun g => nc g.symm) di nw ic
  intro u uj
  by_cases uw : G.Adj u w
  · exact .inl uw
  by_cases uc : G.Adj u c
  · exact .inr (.inl uc)
  exact .inr (.inr (.inr (.inr ((hubSees h t wc wa wb uj uw uc).2 i ia))))

lemma fullPairs (h : one G J) (no : ¬ Cycle G J) (t : Tri G J C a b c)
    (wc : Solo G J C c w) (wa : Full G J C w a) (wb : Full G J C w b)
    (zj : z ∈ J) (nw : ¬ G.Adj z w) (nc : ¬ G.Adj z c) :
    ∀ i, Solo G J C a i → Full G J C i b := by
  intro i ia j jb
  by_contra ij
  apply no
  apply ring5 ia.1 wc.1 jb.1 t.bj t.aj (wa i ia).symm (wb j jb)
    jb.2.1 t.ab.symm ia.2.1.symm ij (solo t.rot.flip wc) (solo t.flip jb)
    (fun g => solo t ia g.symm) (fun g => solo t.rot.rot wc g.symm)
  intro u uj
  by_cases ub : G.Adj u b
  · exact .inr (.inr (.inr (.inl ub)))
  by_cases ua : G.Adj u a
  · exact .inr (.inr (.inr (.inr ua)))
  exact .inl (allHub h no t wc wa wb zj nw nc u (soloOf t.rot.rot uj ua ub) i ia)

def link (G : SimpleGraph (Fin n)) (x y : Fin n) : ℝ := if G.Adj x y then 1 else 0

lemma visitPair (ab : G.Adj a b) (i : Fin n) :
    visit G s(a,b) i = link G i a + link G i b := by
  have eq : s(a,b).toFinset = ({a,b} : Finset _) := by
    ext; simp [Sym2.mem_iff]
  rw [visit,eq,sum_insert (by simpa using ab.ne),sum_singleton]
  rfl

lemma links (p q r x y z : ℝ) (pn : 0 ≤ p) (qn : 0 ≤ q) (rn : 0 ≤ r)
    (xn : 0 ≤ x) (yn : 0 ≤ y) (zn : 0 ≤ z)
    (u : 1 ≤ p ∨ 1 ≤ q ∨ 1 ≤ r)
    (a : 1 ≤ p → 1 ≤ y+z) (b : 1 ≤ q → 1 ≤ x+z) (c : 1 ≤ r → 1 ≤ x+y)
    (ab : 1 ≤ p ∨ 1 ≤ q ∨ 2 ≤ x+y)
    (bc : 1 ≤ q ∨ 1 ≤ r ∨ 2 ≤ y+z)
    (ca : 1 ≤ r ∨ 1 ≤ p ∨ 2 ≤ z+x) :
    3 ≤ p+x+(q+y)+(r+z) := by
  by_cases i : 1 ≤ p
  · have := a i
    rcases bc with j|j|j <;> linarith
  by_cases j : 1 ≤ q
  · have := b j
    rcases ca with k|k|k <;> linarith
  have k := (u.resolve_left i).resolve_left j
  have := (ab.resolve_left i).resolve_left j
  linarith

lemma linkNN (G : SimpleGraph (Fin n)) (a b : Fin n) : 0 ≤ link G a b := by
  unfold link; split <;> norm_num

lemma linkOne (h : G.Adj a b) : link G a b = 1 := if_pos h

lemma twoLink (h : one G J) (t : Tri G J C a b c) (uj : u ∈ J)
    (yb : Solo G J C b y) (wc : Solo G J C c w) (yw : G.Adj y w)
    (ua : 1 ≤ link G u a) : 1 ≤ link G u y + link G u w := by
  have g : G.Adj u a := by
    by_contra n
    rw [link,if_neg n] at ua
    norm_num at ua
  have q := meet h uj t.aj g yb.1 wc.1 yw
  rcases q with p|p|p|p
  · rw [linkOne p]; linarith [linkNN G u w]
  · rw [linkOne p]; linarith [linkNN G u y]
  · exact (solo t.flip yb p.symm).elim
  · exact (solo t.rot.rot wc p.symm).elim

lemma twoFull (t : Tri G J C a b c) (uj : u ∈ J)
    (va : Solo G J C a v) (yb : Solo G J C b y)
    (h : ∀ i, Solo G J C c i → Full G J C i a)
    (g : ∀ i, Solo G J C c i → Full G J C i b) :
    1 ≤ link G u a ∨ 1 ≤ link G u b ∨ 2 ≤ link G u v + link G u y := by
  by_cases m : G.Adj u a
  · exact .inl (linkOne m).ge
  by_cases n : G.Adj u b
  · exact .inr (.inl (linkOne n).ge)
  have c := soloOf t.rot.rot uj m n
  right; right
  rw [linkOne (h _ c _ va),linkOne (g _ c _ yb)]
  norm_num

end
end IM

-- Private source: imAlt
namespace IM
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)}
  {E M : Finset (Sym2 (Fin n))} {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

open scoped Classical
variable {C J : Finset (Fin n)} {i j k u v w y z : Fin n}

variable {c d : Fin n}

lemma fullFlip (f : ∀ i, Solo G J C a i → Full G J C i b) :
    ∀ j, Solo G J C b j → Full G J C j a :=
  fun j hj i hi => (f i hi j hj).symm

lemma prismOf (h : one G J) (t : Tri G J C a b c)
    (ua : Solo G J C a u) (vb : Solo G J C b v) (wc : Solo G J C c w)
    (ab : ∀ i, Solo G J C a i → Full G J C i b)
    (bc : ∀ i, Solo G J C b i → Full G J C i c)
    (ca : ∀ i, Solo G J C c i → Full G J C i a) : Prism G J := by
  let f : Fin 3 → Fin n := fun i => if i = 0 then a else if i = 1 then b else c
  let g : Fin 3 → Fin n := fun i => if i = 0 then u else if i = 1 then v else w
  refine ⟨f,g,?_,?_⟩
  · intro i
    fin_cases i
    · exact pairIn.mpr ⟨ua.2.1.symm,t.aj,ua.1⟩
    · exact pairIn.mpr ⟨vb.2.1.symm,t.bj,vb.1⟩
    · exact pairIn.mpr ⟨wc.2.1.symm,t.cj,wc.1⟩
  intro i hi
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  change 3 ≤ visit G s(a,u) i + (visit G s(b,v) i + visit G s(c,w) i)
  rw [visitPair ua.2.1.symm,visitPair vb.2.1.symm,visitPair wc.2.1.symm,← add_assoc]
  refine links _ _ _ _ _ _ (linkNN ..) (linkNN ..) (linkNN ..) (linkNN ..)
    (linkNN ..) (linkNN ..) ?_ (twoLink h t hi vb wc (bc _ vb _ wc))
    (fun m => by rw [add_comm]; exact twoLink h t.rot hi wc ua (ca _ wc _ ua) m)
    (twoLink h t.rot.rot hi ua vb (ab _ ua _ vb))
    (twoFull t hi ua vb ca (fullFlip bc))
    (twoFull t.rot hi vb wc ab (fullFlip ca))
    (twoFull t.rot.rot hi wc ua bc (fullFlip ab))
  exact (t.dom i hi).imp (fun a => (linkOne a).ge)
    (fun p => p.imp (fun a => (linkOne a).ge) (fun a => (linkOne a).ge))

lemma hubAlt (h : one G J) (nc : ¬ Cycle G J) (m : MinDom G J C) (big : 3 ≤ C.card)
    (hub : Hub G J C) : Balanced G J ∨ Prism G J := by
  obtain ⟨a,b,c,w,t,wc,wa,wb⟩ := hub
  by_cases all : ∀ i ∈ J, G.Adj i w ∨ G.Adj i c
  · exact .inl (pairDom (Subset.refl J) wc.1 t.cj wc.2.1 all)
  push Not at all
  obtain ⟨z,zj,zw,zc⟩ := all
  obtain ⟨u,uj,au⟩ := privateNbr m big (show a ∈ C by simp [t.eq])
  obtain ⟨v,vj,bv⟩ := privateNbr m big (show b ∈ C by simp [t.eq])
  right
  exact prismOf h t (u:=u) (v:=v) ⟨uj,au⟩ ⟨vj,bv⟩ wc
    (fullPairs h nc t wc wa wb zj zw zc)
    (fullFlip (allHub h nc t.flip wc wb wa zj zw zc))
    (allHub h nc t wc wa wb zj zw zc)

lemma getSolo (d : Dom G J C) (uj : u ∈ J) (s : (contacts G C u).card ≤ 1) :
    ∃ a ∈ C, Solo G J C a u := by
  obtain ⟨a,ac,ua⟩ := d u uj
  exact ⟨a,ac,uj,ua,fun b bc ne ub => ne (card_le_one_iff.mp s
    (mem_filter.mpr ⟨bc,ub⟩) (mem_filter.mpr ⟨ac,ua⟩))⟩

lemma saneTwo (m : Sane G J C) (sz : C.card = 2) : Balanced G J := by
  obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp sz
  have ac : a ∈ C := by simp [eq]
  have bc : b ∈ C := by simp [eq]
  apply pairDom m.1 ac bc (m.2.1 _ ac _ bc ne)
  intro i hi
  simpa [eq] using m.2.2 i hi

lemma triOf (m : Sane G J C) (sz : C.card = 3) (ac : a ∈ C) (bc : b ∈ C)
    (ne : a ≠ b) : ∃ c, Tri G J C a b c := by
  have o : ¬ C ⊆ {a,b} := by
    intro g
    have d := card_le_card g
    simp [sz,ne] at d
  obtain ⟨c,cc,out⟩ := not_subset.mp o
  simp at out
  have eq : C = {a,b,c} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset ac (insert_subset bc (singleton_subset_iff.mpr cc)))
    simp [sz,ne,(Ne.symm out.1),(Ne.symm out.2)]
  refine ⟨c,m.1 ac,m.1 bc,m.1 cc,m.2.1 _ ac _ bc ne,
    m.2.1 _ bc _ cc (Ne.symm out.2),m.2.1 _ cc _ ac out.1,eq,?_⟩
  intro i hi
  simpa [eq] using m.2.2 i hi

lemma triangleAlt (h : one G J) (nc : ¬ Cycle G J) (m : MinDom G J C)
    (sz : C.card = 3) : Balanced G J ∨ Prism G J := by
  by_cases ok : ∀ a ∈ J, ∀ b ∈ J, G.Adj a b →
      C.card ≤ (contacts G C a).card + (contacts G C b).card
  · exact .inl ⟨C,m.1,m.2.1,ok⟩
  push Not at ok
  obtain ⟨u,uj,v,vj,uv,bad⟩ := ok
  have p := contactPos m.1.2.2 uj
  have q := contactPos m.1.2.2 vj
  obtain ⟨a,ac,s⟩ := getSolo m.1.2.2 uj (by omega)
  obtain ⟨b,bc,r⟩ := getSolo m.1.2.2 vj (by omega)
  have ne : a ≠ b := by
    rintro rfl
    have small : (C.erase a).card ≤ 1 := by
      apply card_le_one_iff.mpr
      intro i j hi hj
      obtain ⟨ia,ic⟩ := mem_erase.mp hi
      obtain ⟨ja,jc⟩ := mem_erase.mp hj
      exact missOne h m.1.1 m.1.2.1 uj vj uv ic (s.2.2 i ic ia) (r.2.2 i ic ia)
        jc (s.2.2 j jc ja) (r.2.2 j jc ja)
    have := card_erase_add_one ac
    omega
  obtain ⟨c,t⟩ := triOf m.1 sz ac bc ne
  obtain ⟨w,wj,sw⟩ := privateNbr m sz.ge (show c ∈ C by simp [t.eq])
  have wc : Solo G J C c w := ⟨wj,sw⟩
  apply hubAlt h nc m sz.ge
  rcases thirdSide h nc t s r uv with k|k
  · exact hubFrom h nc t s wc k
  · exact hubFrom h nc t.flip r wc k

theorem structural (h : one G J) (live : Live G J) (ne : (inside G J).Nonempty) :
    Cycle G J ∨ Balanced G J ∨ Prism G J := by
  classical
  by_cases nc : Cycle G J
  · exact .inl nc
  right
  obtain ⟨D,s,big⟩ := (initialClique h live ne).resolve_left nc
  let S := J.powerset.filter fun C => Sane G J C ∧ 2 ≤ C.card
  have mem (C) : C ∈ S ↔ Sane G J C ∧ 2 ≤ C.card :=
    ⟨fun g => (mem_filter.mp g).2,fun g => mem_filter.mpr ⟨mem_powerset.mpr g.1.1,g⟩⟩
  obtain ⟨C,hc,min⟩ := S.exists_min_image Finset.card ⟨D,(mem D).mpr ⟨s,big⟩⟩
  obtain ⟨t,two⟩ := (mem C).mp hc
  have m : MinDom G J C := ⟨t,two,fun U d g => min U ((mem _).mpr ⟨d,g⟩)⟩
  by_cases g : 4 ≤ C.card
  · exact .inl (bigBalanced h m g)
  by_cases k : C.card = 2
  · exact .inl (saneTwo t k)
  exact triangleAlt h nc m (by omega)

end
end IM

-- Private source: p7Base
/- GearoidDC / Codex, finite correction. Simultaneous scaling proposed by
   the coordinator. Uses @ryansolves' endpoint characterization. The row
   calculation follows incident_card_succ, Lift.lean and IM.starRow
   in the parallel private Graph.lean. All declarations are independent
   of the upstream statement theorem. -/
namespace IMCorrection
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)}
  {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

def load (G : SimpleGraph (Fin n)) (x : Sym2 (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ e ∈ edges G with i ∈ e, x e

lemma pair : s(a,b) ∈ edges G ↔ G.Adj a b := by simp [edges]

lemma nonneg (hx : feasible G x) (i : Fin n) : 0 ≤ load G x i :=
  sum_nonneg fun _ he => hx.1 _ (mem_filter.mp he).1

lemma one (hx : feasible G x) (i : Fin n) : load G x i ≤ 1 := by
  unfold load
  by_cases h : ((edges G).filter fun e => i ∈ e).Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨ha,hb⟩ := mem_filter.mp he
    apply le_trans _ (hx.2 _ ha)
    apply sum_le_sum_of_subset_of_nonneg _ (fun f hf _ => hx.1 _ (mem_filter.mp hf).1)
    intro f hf
    exact mem_filter.mpr ⟨(mem_filter.mp hf).1,nonempty_iff_ne_empty.mp
      ⟨i,mem_inter.mpr ⟨Sym2.mem_toFinset.mpr hb,Sym2.mem_toFinset.mpr (mem_filter.mp hf).2⟩⟩⟩
  · rw [not_nonempty_iff_eq_empty.mp h,sum_empty]
    norm_num

lemma row (hx : feasible G x) (h : G.Adj a b) :
    load G x a + load G x b ≤ 1 + x s(a,b) := by
  have he := pair.mpr h
  have eq : incidentBlock G s(a,b) = ((edges G).filter fun e => a ∈ e) ∪
      ((edges G).filter fun e => b ∈ e) := by
    ext f
    simp only [incidentBlock,mem_filter,← nonempty_iff_ne_empty,Finset.Nonempty,
      mem_inter,Sym2.mem_toFinset,Sym2.mem_iff,mem_union]
    grind
  have common : ((edges G).filter fun e => a ∈ e) ∩
      ((edges G).filter fun e => b ∈ e) = {s(a,b)} := by
    ext f
    simp only [mem_inter,mem_filter,mem_singleton]
    constructor
    · exact fun g => (Sym2.mem_and_mem_iff h.ne).mp ⟨g.1.2,g.2.2⟩
    · rintro rfl
      exact ⟨⟨he,Sym2.mem_mk_left ..⟩,⟨he,Sym2.mem_mk_right ..⟩⟩
  unfold load
  rw [← sum_union_inter,← eq,common,sum_singleton]
  exact add_le_add_left (hx.2 _ he) _

lemma spokeSum (hx : feasible G x) {U : Finset (Fin n)}
    (h : ∀ j ∈ U, G.Adj a j) : (∑ j ∈ U, x s(a,j)) ≤ load G x a := by
  have sub : U.image (fun j => s(a,j)) ⊆ (edges G).filter (a ∈ ·) := by
    intro e he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨pair.mpr (h j hj),Sym2.mem_mk_left ..⟩
  rw [← sum_image (f:=x) (g:=fun j => s(a,j)) (by
    intro i _ j _ eq
    simp only [Sym2.eq_iff] at eq
    grind)]
  exact sum_le_sum_of_subset_of_nonneg sub fun _ he _ => hx.1 _ (mem_filter.mp he).1

theorem excessBudget [DecidableRel G.Adj] (hx : feasible G x) (i : Fin n) :
    (∑ j ∈ G.neighborFinset i, max 0 (load G x i + load G x j - 1)) ≤ load G x i := by
  refine le_trans ?_ (spokeSum hx (a:=i) (U:=G.neighborFinset i)
    fun _ hj => (G.mem_neighborFinset _ _).mp hj)
  apply sum_le_sum
  intro j hj
  have adj := (G.mem_neighborFinset _ _).mp hj
  exact max_le (hx.1 _ (pair.mpr adj)) (by linarith only [row hx adj])

def high (G : SimpleGraph (Fin n)) (x : Sym2 (Fin n) → ℝ) :=
  univ.filter fun i => 1/2 < load G x i

@[simp] lemma mem_high : a ∈ high G x ↔ 1/2 < load G x a := by simp [high]

lemma highBudget [DecidableRel G.Adj] (hx : feasible G x) (hi : a ∈ high G x) :
    (∑ j ∈ G.neighborFinset a ∩ high G x, (load G x j - 1/2)) ≤ 1/2 := by
  let U := G.neighborFinset a ∩ high G x
  have adj (j) (hj : j ∈ U) := (G.mem_neighborFinset _ _).mp (mem_inter.mp hj).1
  by_cases g : U.Nonempty
  · obtain ⟨t,ht⟩ := g
    have pos := mem_high.mp hi
    have A := single_le_sum (f:=fun _ => load G x a-1/2)
      (fun _ _ => sub_nonneg.mpr pos.le) ht
    have B : (∑ j ∈ U, ((load G x a - 1/2) + (load G x j - 1/2))) ≤ load G x a := by
      refine le_trans ?_ (spokeSum hx adj)
      exact sum_le_sum fun j hj => by linarith only [row hx (adj j hj)]
    rw [sum_add_distrib] at B
    change (∑ j ∈ U, (load G x j - 1/2)) ≤ 1/2
    linarith only [A,B]
  · change (∑ j ∈ U, (load G x j - 1/2)) ≤ 1/2
    rw [not_nonempty_iff_eq_empty.mp g,sum_empty]
    norm_num

end
end IMCorrection
namespace IMCorrection
open Finset OMA.S_arxiv_1812_05930
noncomputable section
variable {n : ℕ}
def bounded (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (k : ℕ) :=
  ∀ M, inducedMatching G M → (∀ e ∈ M, ∀ i ∈ e, i ∈ V) → M.card ≤ k


end
end IMCorrection

-- Private source: p7Contact
/- GearoidDC / Codex. Alternative pentagons from the independent transfer
   Phase 5, in the private-edge setting of @chillout222. Each replacement
   is made on the original cycle. -/
namespace IMCorrection
open Finset OMA.S_arxiv_1812_05930 OMA.R_arxiv_1812_05930_R1
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)}
  {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

variable {V : Finset (Fin n)}

lemma noPair (bd : bounded G V 1) {u v z w : Fin n}
    (hu : u ∈ V) (hv : v ∈ V) (hz : z ∈ V) (hw : w ∈ V)
    (uv : G.Adj u v) (zw : G.Adj z w) :
    G.Adj u z ∨ G.Adj u w ∨ G.Adj v z ∨ G.Adj v w := by
  by_contra! h
  have ne : s(u,v) ≠ s(z,w) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with g|g
    · exact h.2.1 (g.2 ▸ uv)
    · exact h.1 (g.2 ▸ uv)
  have no (i j) (hi : i ∈ s(u,v)) (hj : j ∈ s(z,w)) : ¬ G.Adj i j := by
    rcases Sym2.mem_iff.mp hi with rfl|rfl <;> rcases Sym2.mem_iff.mp hj with rfl|rfl <;> tauto
  have im : inducedMatching G {s(u,v),s(z,w)} := by
    apply induced_iff_endpoints.mpr
    constructor
    · exact insert_subset (pair.mpr uv) (singleton_subset_iff.mpr (pair.mpr zw))
    intro e he f hf i hi j hj adj
    simp only [mem_insert,mem_singleton] at he hf
    rcases he with rfl|rfl <;> rcases hf with rfl|rfl
    · rfl
    · exact (no _ _ hi hj adj).elim
    · exact (no _ _ hj hi adj.symm).elim
    · rfl
  have h1 := bd _ im (by
    intro e he i hi
    simp only [mem_insert,mem_singleton] at he
    rcases he with rfl|rfl <;> rcases Sym2.mem_iff.mp hi with rfl|rfl <;> assumption)
  simp [ne] at h1

/-- A maximum-degree representative into B sees the entire contacted part of B. -/
theorem fullRep (bd : bounded G V 1) (A B : Finset (Fin n))
    (subA : A ⊆ V) (subB : B ⊆ V) (sa : G.IsIndepSet A) (sb : G.IsIndepSet B)
    (ne : A.Nonempty) :
    ∃ x ∈ A, ∀ y ∈ B, (∃ z ∈ A, G.Adj z y) → G.Adj x y := by
  classical
  let F := fun x => B.filter (G.Adj x)
  obtain ⟨x,hx,maximal⟩ := A.exists_max_image (fun x => (F x).card) ne
  refine ⟨x,hx,?_⟩
  rintro y hy ⟨z,hz,zy⟩
  by_contra miss
  have sub : F x ⊆ F z := by
    intro w hw
    obtain ⟨wb,xw⟩ := mem_filter.mp hw
    apply mem_filter.mpr
    refine ⟨wb,?_⟩
    rcases noPair bd (subA hx) (subB wb) (subA hz) (subB hy) xw zy with a|a|a|a
    · exact (sa hx hz a.ne a).elim
    · exact (miss a).elim
    · exact a.symm
    · exact (sb wb hy a.ne a).elim
  exact miss (mem_filter.mp ((eq_of_subset_of_card_le sub (maximal z hz)).symm ▸
    (show y ∈ F z from mem_filter.mpr ⟨hy,zy⟩) : y ∈ F x)).2

def cyc (i j : Fin 5) : Prop := j=i+1 ∨ i=j+1
instance (i j : Fin 5) : Decidable (cyc i j) :=
  inferInstanceAs (Decidable (j=i+1 ∨ i=j+1))

lemma outside : ∀ i j : Fin 5, cyc i j →
    ∃ r s, cyc i r ∧ cyc j s ∧ ¬cyc i s ∧ ¬cyc j r ∧ ¬cyc r s := by decide
lemma opposite : ∀ i : Fin 5, ∃ r s, cyc r s ∧ ¬cyc i r ∧ ¬cyc i s := by decide
lemma common : ∀ i j : Fin 5, i ≠ j → ¬cyc i j →
    ∃ k, ∀ r, cyc k r ↔ r=i ∨ r=j := by decide
lemma few : ∀ i j : Fin 5, i=j ∨ cyc i j →
    ∃ r s, cyc r s ∧ ¬cyc i r ∧ ¬cyc i s ∧ r ≠ i ∧ r ≠ j ∧ s ≠ i ∧ s ≠ j := by decide

structure Pentagon (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (c : Fin 5 → Fin n) : Prop where
  inside : ∀ i, c i ∈ V
  inj : Function.Injective c
  cycle : ∀ i j, G.Adj (c i) (c j) ↔ cyc i j
  dom : ∀ x ∈ V, ∃ i, G.Adj x (c i)

variable {c : Fin 5 → Fin n}
def profile (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (c : Fin 5 → Fin n)
    (i : Fin 5) : Finset (Fin n) := by
  classical
  exact V.filter fun x => ∀ j, G.Adj x (c j) ↔ cyc i j

lemma prof {i} : a ∈ profile G V c i ↔ a ∈ V ∧ ∀ j, G.Adj a (c j) ↔ cyc i j := by
  classical
  exact mem_filter

lemma own (P : Pentagon G V c) (i : Fin 5) : c i ∈ profile G V c i :=
  prof.mpr ⟨P.inside i,P.cycle i⟩

lemma pureStable (bd : bounded G V 1) (P : Pentagon G V c) (i) :
    G.IsIndepSet (profile G V c i) := by
  intro x hx y hy _ xy
  obtain ⟨r,s,rs,ir,is'⟩ := opposite i
  obtain ⟨xv,fx⟩ := prof.mp hx
  obtain ⟨yv,fy⟩ := prof.mp hy
  have h := noPair bd xv yv (P.inside r) (P.inside s) xy ((P.cycle r s).mpr rs)
  rw [fx,fx,fy,fy] at h
  tauto

lemma successive (bd : bounded G V 1) (P : Pentagon G V c) {i j}
    (ij : cyc i j) (ha : a ∈ profile G V c i) (hb : b ∈ profile G V c j) :
    G.Adj a b := by
  obtain ⟨r,s,ir,js,is',jr,rs⟩ := outside i j ij
  obtain ⟨av,fa⟩ := prof.mp ha
  obtain ⟨bv,fb⟩ := prof.mp hb
  rcases noPair bd av (P.inside r) bv (P.inside s) ((fa r).mpr ir) ((fb s).mpr js)
      with g|g|g|g
  · exact g
  · exact (is' ((fa s).mp g)).elim
  · exact (jr ((fb r).mp g.symm)).elim
  · exact (rs ((P.cycle r s).mp g)).elim

lemma another (bd : bounded G V 1) (P : Pentagon G V c) (av : a ∈ V) {i}
    (hi : G.Adj a (c i)) : ∃ j, j ≠ i ∧ G.Adj a (c j) := by
  obtain ⟨r,s,rs,ir,is',ri,_,si,_⟩ := few i i (Or.inl rfl)
  rcases noPair bd av (P.inside i) (P.inside r) (P.inside s) hi
      ((P.cycle r s).mpr rs) with g|g|g|g
  · exact ⟨r,ri,g⟩
  · exact ⟨s,si,g⟩
  · exact (ir ((P.cycle i r).mp g)).elim
  · exact (is' ((P.cycle i s).mp g)).elim

def hits (G : SimpleGraph (Fin n)) (c : Fin 5 → Fin n) (x : Fin n) : Finset (Fin 5) := by
  classical
  exact univ.filter fun i => G.Adj x (c i)

@[simp] lemma hit {i} : i ∈ hits G c a ↔ G.Adj a (c i) := by
  classical
  simp [hits]

lemma two (bd : bounded G V 1) (P : Pentagon G V c) (av : a ∈ V) :
    2 ≤ (hits G c a).card := by
  obtain ⟨i,hi⟩ := P.dom a av
  obtain ⟨j,ne,hj⟩ := another bd P av hi
  have sub : ({j,i} : Finset (Fin 5)) ⊆ hits G c a :=
    insert_subset (hit.mpr hj) (singleton_subset_iff.mpr (hit.mpr hi))
  simpa [ne] using card_le_card sub

theorem classify (bd : bounded G V 1) (P : Pentagon G V c) (av : a ∈ V) :
    3 ≤ (hits G c a).card ∨ ∃ i, a ∈ profile G V c i := by
  by_cases g : 3 ≤ (hits G c a).card
  · exact Or.inl g
  right
  have h := two bd P av
  obtain ⟨i,j,ne,eq⟩ := card_eq_two.mp (show (hits G c a).card = 2 by omega)
  have both (r) : G.Adj a (c r) ↔ r=i ∨ r=j := by rw [← hit,eq]; simp
  have nc : ¬cyc i j := by
    intro ij
    obtain ⟨r,s,rs,ir,is',ri,rj,si,sj⟩ := few i j (Or.inr ij)
    have bad := noPair bd av (P.inside i) (P.inside r) (P.inside s)
      ((both i).mpr (Or.inl rfl)) ((P.cycle r s).mpr rs)
    rw [both,both,P.cycle,P.cycle] at bad
    tauto
  obtain ⟨k,hk⟩ := common i j ne nc
  exact ⟨k,prof.mpr ⟨av,fun j => (both j).trans (hk j).symm⟩⟩

lemma swapFrame (bd : bounded G V 1) (P : Pentagon G V c) {i}
    (ha : a ∈ profile G V c i) : Pentagon G V (Function.update c i a) := by
  obtain ⟨av,pa⟩ := prof.mp ha
  have inside (r) : Function.update c i a r ∈ V := by
    by_cases hr : r=i
    · simpa [hr] using av
    · simpa [hr] using P.inside r
  have cycle (r s) : G.Adj (Function.update c i a r) (Function.update c i a s) ↔ cyc r s := by
    by_cases hr : r=i <;> by_cases hs : s=i
    · subst r; subst s
      have h : ¬cyc i i := by rw [← P.cycle]; simp
      simp [h]
    · subst r; simpa [hs] using pa s
    · subst s
      have e : cyc i r ↔ cyc r i := by unfold cyc; tauto
      rw [Function.update_self,Function.update_of_ne hr,G.adj_comm,pa,e]
    · simpa [hr,hs] using P.cycle r s
  refine ⟨inside,?_,cycle,?_⟩
  · intro j k eq
    have sep : ∀ u v : Fin 5, u ≠ v → ∃ t, cyc u t ∧ ¬cyc v t := by decide
    by_contra ne
    obtain ⟨t,yes,no⟩ := sep j k ne
    have a1 := (cycle j t).mpr yes
    rw [eq] at a1
    exact no ((cycle k t).mp a1)
  · intro x xv
    obtain ⟨r,hr⟩ := P.dom _ xv
    by_cases ri : r=i
    · subst r
      obtain ⟨s,si,hs⟩ := another bd P xv hr
      exact ⟨s,by simpa [si] using hs⟩
    · exact ⟨r,by simpa [ri] using hr⟩

/-- All chords to the indicated class gain a third contact simultaneously. -/
theorem alternate (bd : bounded G V 1) (P : Pentagon G V c) (i j : Fin 5)
    (nc : ¬cyc j i) :
    ∃ r ∈ profile G V c i, Pentagon G V (Function.update c i r) ∧
      ∀ y ∈ profile G V c j, (∃ z ∈ profile G V c i, G.Adj z y) →
        3 ≤ (hits G (Function.update c i r) y).card := by
  obtain ⟨r,hr,see⟩ := fullRep bd (profile G V c i) (profile G V c j)
    (fun _ hx => (prof.mp hx).1) (fun _ hx => (prof.mp hx).1)
    (pureStable bd P i) (pureStable bd P j) ⟨_,own P i⟩
  refine ⟨r,hr,swapFrame bd P hr,?_⟩
  intro y hy chord
  have gained : i ∈ hits G (Function.update c i r) y := by
    rw [hit,Function.update_self]
    exact (see _ hy chord).symm
  have missed : i ∉ hits G c y := fun h => nc (((prof.mp hy).2 i).mp (hit.mp h))
  have sub : insert i (hits G c y) ⊆ hits G (Function.update c i r) y := by
    intro t ht
    rcases mem_insert.mp ht with rfl|ht
    · exact gained
    · have hti : t ≠ i := fun e => missed (e ▸ ht)
      rw [hit,Function.update_of_ne hti]
      exact hit.mp ht
  have bound := card_le_card sub
  rw [card_insert_of_notMem missed] at bound
  have tw := two bd P (prof.mp hy).1
  omega

end
end IMCorrection

-- Private source: huHuFive
/- GearoidDC / Codex, private. Simultaneous five alternatives in Sharp.md.
   Uses phase7/Contact.lean by the correction team, including alternate.
   Each choice starts from the same original dominating pentagon. -/
namespace HuFive
open Finset IMCorrection OMA.S_arxiv_1812_05930
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} {V : Finset (Fin n)}
    {c : Fin 5 → Fin n} {a b : Fin n}

def Next (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (c : Fin 5 → Fin n)
    (a b : Fin n) : Prop :=
  ∃ i j, a ∈ profile G V c i ∧ b ∈ profile G V c j ∧ cyc i j

def count (G : SimpleGraph (Fin n)) (C : Fin 5 → Fin 5 → Fin n) (a : Fin n) : ℝ :=
  ∑ r, ((hits G (C r) a).card : ℝ)

structure Frames (G : SimpleGraph (Fin n)) (V : Finset (Fin n)) (c : Fin 5 → Fin n)
    (C : Fin 5 → Fin 5 → Fin n) : Prop where
  valid : ∀ i, Pentagon G V (C i)
  unchanged : ∀ i j, j ≠ i → C i j = c j
  base : ∀ a ∈ V, 10 ≤ count G C a
  bonus : ∀ a ∈ V, ∀ b ∈ V, G.Adj a b → ¬Next G V c a b →
    11 ≤ count G C a ∨ 11 ≤ count G C b

private lemma retains {C : Fin 5 → Fin 5 → Fin n}
    (keep : ∀ i j, j ≠ i → C i j = c j) (rich : 3 ≤ (hits G c a).card) :
    ∃ r, 3 ≤ (hits G (C r) a).card := by
  by_cases all : hits G c a = univ
  · refine ⟨0,le_trans ?_ (card_le_card (s:=univ.erase (0 : Fin 5)) ?_)⟩
    · simp
    intro j hj
    rw [hit,keep _ _ (mem_erase.mp hj).1,← hit,all]
    exact mem_univ _
  · have ex : ∃ i, i ∉ hits G c a := by
      by_contra! h
      exact all (eq_univ_of_forall h)
    obtain ⟨i,hi⟩ := ex
    refine ⟨i,rich.trans (card_le_card ?_)⟩
    intro j hj
    have ne : j ≠ i := fun e => hi (e ▸ hj)
    rw [hit,keep i j ne]
    exact hit.mp hj

theorem five (bd : bounded G V 1) (P : Pentagon G V c) :
    ∃ C, Frames G V c C := by
  have nc : ∀ i : Fin 5, ¬cyc (i+2) i := by decide
  choose r hr ok gain using fun i => alternate bd P i (i+2) (nc i)
  let C := fun i => Function.update c i (r i)
  have keep (i j) (ne : j ≠ i) : C i j = c j := Function.update_of_ne ne _ _
  have floor (a) (ha : a ∈ V) (i) : (2 : ℝ) ≤ (hits G (C i) a).card := by
    exact_mod_cast two bd (ok i) ha
  have more (a) (ha : a ∈ V) (i) (h : 3 ≤ (hits G (C i) a).card) : 11 ≤ count G C a := by
    have bound := single_le_sum (s:=univ) (f:=fun k => ((hits G (C k) a).card : ℝ)-2)
      (fun k _ => sub_nonneg.mpr (floor a ha k)) (mem_univ i)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at bound
    have m : (3:ℝ) ≤ (hits G (C i) a).card := by exact_mod_cast h
    norm_num only [card_univ,Fintype.card_fin,Nat.cast_ofNat] at bound
    unfold count
    linarith only [bound,m]
  have rich (a) (ha : a ∈ V) (h : 3 ≤ (hits G c a).card) : 11 ≤ count G C a := by
    obtain ⟨i,hi⟩ := retains keep h
    exact more _ ha i hi
  refine ⟨C,ok,keep,?_,?_⟩
  · intro a ha
    exact le_trans (show (10:ℝ) ≤ ∑ _ : Fin 5, (2:ℝ) by norm_num)
      (sum_le_sum fun i _ => floor _ ha i)
  · intro a ha b hb adj no
    rcases classify bd P ha with h|⟨i,hi⟩
    · exact Or.inl (rich a ha h)
    rcases classify bd P hb with h|⟨j,hj⟩
    · exact Or.inr (rich b hb h)
    have cases : ∀ i j : Fin 5, i = j ∨ cyc i j ∨ j=i+2 ∨ i=j+2 := by decide
    rcases cases i j with eq|ij|eq|eq
    · subst j
      exact (pureStable bd P i hi hj adj.ne adj).elim
    · exact (no ⟨i,j,hi,hj,ij⟩).elim
    · subst j
      exact Or.inr (more b hb i (gain i b hj ⟨a,hi,adj⟩))
    · subst i
      exact Or.inl (more a ha j (gain j a hi ⟨b,hj,adj.symm⟩))

end
end HuFive

-- Private source: huHuTax
/- GearoidDC / Codex, private. A common vertex-price vector for all
   orientations of every internal edge of a dominating pentagon graph.
   Reuses the correction team's finite interval lemma in HuContact. -/
namespace HuFive
open Finset IMCorrection OMA.S_arxiv_1812_05930
noncomputable section
variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {V : Finset (Fin n)} {c : Fin 5 → Fin n} {C : Fin 5 → Fin 5 → Fin n}
    {x : Sym2 (Fin n) → ℝ} {a b : Fin n}

theorem surcharge (hx : feasible G x) (bd : bounded G V 1) (P : Pentagon G V c) :
    ∃ q : Fin n → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i ∈ V, q i) ≤ 5 ∧
      ∀ a b, Next G V c a b → load G x a + load G x b - 1 ≤ q b := by
  have ex (i) := (profile G V c i).exists_max_image (load G x) ⟨_,own P i⟩
  choose p hp hi using ex
  let f := fun (i : Fin 5) (b : Fin n) =>
    if G.Adj (p i) b then max 0 (load G x (p i) + load G x b - 1) else 0
  have nn (i b) : 0 ≤ f i b := by unfold f; split; exact le_max_left ..; exact le_rfl
  refine ⟨fun b => ∑ i, f i b,fun b => sum_nonneg fun _ _ => nn _ _,?_,?_⟩
  · rw [sum_comm]
    apply le_trans _ (show (∑ _ : Fin 5, (1:ℝ)) ≤ 5 by norm_num)
    apply sum_le_sum
    intro i _
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ V) (fun b _ _ => nn i b))
    have nb : univ.filter (G.Adj (p i)) = G.neighborFinset (p i) := by ext; simp
    unfold f
    rw [← sum_filter,nb]
    exact (excessBudget hx _).trans (one hx _)
  · rintro a b ⟨i,j,ha,hb,ij⟩
    refine le_trans ?_ (single_le_sum (f:=fun i => f i b) (fun i _ => nn i b) (mem_univ i))
    unfold f
    rw [if_pos (successive bd P ij (hp i) hb)]
    exact le_trans (by linarith only [hi i a ha]) (le_max_right ..)


end
end HuFive

-- Private source: huHuWitness
/- Private GearoidDC / Codex. The pentagon case of IM.Witness from
   im-lean-1812/Local.lean. Frozen stars and constants follow their
   larger-offset route. The five alternatives are shared by all rows. -/
namespace HuBridge
open Finset IM IMCorrection HuFive OMA.S_arxiv_1812_05930
noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {A J V : Finset (Fin n)}
    {c : Fin 5 → Fin n} {C : Fin 5 → Fin 5 → Fin n}
    {x : Sym2 (Fin n) → ℝ} {a b : Fin n} {L : Fin n → ℝ}
    {R : Type} {T : Finset R} {r : R → Flow n}

lemma boundOne (h : IM.one G J) (sub : V ⊆ J) : bounded G V 1 := by
  intro M hm sup
  exact h M (fun e he => memIn.mpr ⟨hm.1 he,fun a ha => sub (sup e he a ha)⟩) hm

lemma lowerStar (hx : feasible G x) (A : Finset (Fin n)) (i : Fin n) :
    star (inside G A) x i ≤ load G x i := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨he,hi⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(memIn.mp he).1,hi⟩
  · exact fun _ he _ => hx.1 _ (mem_filter.mp he).1

lemma reserve (hx : feasible G x) (A : Finset (Fin n))
    (sep : separated G J (star (inside G A) x)) (h : IM.one G J)
    (sub : V ⊆ J) (F : Frames G V c C) :
    ∃ t : Fin n → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i ∈ V, t i) ≤ 25*222778 ∧
      ∀ i ∈ V, lowSet G J (star (inside G A) x) i → 15 ≤ HuFive.count G C i + t i := by
  let L := star (inside G A) x
  let f := fun k i => if (hits G (C k) i).card ≤ 2 ∧ lowSet G J L i then (1:ℝ) else 0
  have nn (k i) : 0 ≤ f k i := by unfold f; split <;> norm_num
  have bd := boundOne h sub
  refine ⟨fun i => ∑ k, f k i,fun i => sum_nonneg fun _ _ => nn _ _,?_,?_⟩
  · rw [sum_comm]
    apply le_trans _ (show (∑ _ : Fin 5, (5*222778:ℝ)) ≤ 25*222778 by norm_num)
    apply sum_le_sum
    intro k _
    let B := fun j => (profile G V (C k) j).filter (lowSet G J L)
    have small (j) (_ : j ∈ univ) : (B j).card ≤ 222778 := by
      have ind := pureStable bd (F.valid k) j
      have stable : IM.stable G (B j) := by
        intro a ha b hb ab
        exact ind (mem_filter.mp ha).1 (mem_filter.mp hb).1 ab.ne ab
      simpa using lowCap hx A sep h stable (fun i hi => (mem_filter.mp hi).2)
    have incl : V.filter (fun i => (hits G (C k) i).card ≤ 2 ∧ lowSet G J L i)
        ⊆ univ.biUnion B := by
      intro i hi
      obtain ⟨iv,le,lo⟩ := mem_filter.mp hi
      rcases classify bd (F.valid k) iv with rich|⟨j,hj⟩
      · omega
      exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hj,lo⟩⟩
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    have g := (card_le_card incl).trans (card_biUnion_le_card_mul _ _ _ small)
    rw [card_univ,Fintype.card_fin] at g
    exact_mod_cast g
  · intro i hi large
    unfold HuFive.count
    rw [← sum_add_distrib]
    apply le_trans (show (15:ℝ) ≤ ∑ _ : Fin 5, (3:ℝ) by norm_num)
    apply sum_le_sum
    intro k _
    have tw : (2:ℝ) ≤ (hits G (C k) i).card := by exact_mod_cast two bd (F.valid k) hi
    by_cases small : (hits G (C k) i).card ≤ 2
    · rw [show f k i = 1 from if_pos ⟨small,large⟩]
      linarith
    · have h : (3:ℝ) ≤ (hits G (C k) i).card := by
        exact_mod_cast (show 3 ≤ (hits G (C k) i).card by omega)
      exact h.trans (le_add_of_nonneg_right (nn k i))


def baseUse (G : SimpleGraph (Fin n)) (C : Fin 5 → Fin 5 → Fin n) (w : Flow n) :=
    HuFive.count G C w.i * w.u + HuFive.count G C w.j * (w.v-w.f)

set_option maxHeartbeats 600000 in
lemma localRow (F : Frames G V c C) (sub : V ⊆ J)
    {w : Flow n} (g : w.good G V L) (q t : Fin n → ℝ)
    (qn : ∀ i, 0 ≤ q i) (tn : ∀ i, 0 ≤ t i)
    (cover : ∀ a b, Next G V c a b → L a + L b - 1 ≤ q b)
    (large : ∀ i ∈ V, lowSet G J L i → 15 ≤ HuFive.count G C i + t i) :
    25*w.z ≤ baseUse G C w + (25*q w.j+t w.j)*w.v := by
  obtain ⟨edge,ord,z,f,u,v,sm⟩ := g
  obtain ⟨adj,a,b⟩ := pairIn.mp edge
  have vn : 0 ≤ w.v := by linarith only [v,z,f]
  have qa := mul_nonneg (qn w.j) vn
  have ta := mul_nonneg (tn w.j) vn
  have l := mul_le_mul_of_nonneg_right (F.base _ a) (z.trans u)
  have m := mul_le_mul_of_nonneg_right (F.base _ b) (show 0 ≤ w.v-w.f by linarith only [z,v])
  unfold baseUse
  by_cases small : L w.i + L w.j ≤ 1.003
  · obtain ⟨zero,d⟩ := sm small
    rw [zero,sub_zero] at m ⊢
    have zv : w.z ≤ w.v := by linarith only [v,f]
    by_cases next : Next G V c w.i w.j
    · have h := mul_le_mul_of_nonneg_right (max_le (qn w.j) (cover _ _ next)) z
      have k := mul_le_mul_of_nonneg_left zv (qn w.j)
      linarith only [l,m,d,h,k,ta]
    · have h := mul_le_mul_of_nonneg_right
        (show max 0 (L w.i+L w.j-1) ≤ 0.003 from max_le (by norm_num) (by linarith)) z
      rcases F.bonus _ a _ b adj next with left|right
      · have ll := mul_le_mul_of_nonneg_right left (z.trans u)
        linarith only [ll,m,d,h,u,z,qa,ta]
      · have mm := mul_le_mul_of_nonneg_right right vn
        linarith only [l,mm,d,h,zv,z,qa,ta]
  · have low : lowSet G J L w.j :=
      ⟨sub b,w.i,sub a,adj,by linarith only [ord,small],lt_of_not_ge small⟩
    have p := mul_le_mul_of_nonneg_right (large _ b low)
      (show 0 ≤ w.v-w.f by linarith only [z,v])
    linarith only [p,qa,l,v,u,mul_nonneg (tn w.j) f]

lemma collect (good : ∀ t ∈ T, (r t).good G V L)
    (fit : ∀ i, (∑ t ∈ T, (r t).atV i) ≤ 1)
    (q : Fin n → ℝ) (nn : ∀ i, 0 ≤ q i) :
    (∑ t ∈ T, q (r t).j * (r t).v) ≤ ∑ i ∈ V, q i := by
  have bound (i) : (∑ t ∈ T, if i = (r t).j then (r t).v else 0) ≤ 1 := by
    refine le_trans ?_ (fit i)
    apply sum_le_sum
    intro t ht
    unfold Flow.atV
    apply le_add_of_nonneg_left
    split
    · exact (good t ht).2.2.1.trans (good t ht).2.2.2.2.1
    · exact le_rfl
  calc
    _ = ∑ i ∈ V, q i * ∑ t ∈ T, if i = (r t).j then (r t).v else 0 := by
      simp only [mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      simp [(pairIn.mp (good t ht).1).2.2]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_of_le_one_right (nn i) (bound i)


def side (c : Fin 5 → Fin n) (i : Fin 5) := s(c i,c (i+1))

lemma sideIn (P : Pentagon G V c) (sub : V ⊆ J) (i : Fin 5) : side c i ∈ inside G J :=
  pairIn.mpr ⟨(P.cycle i (i+1)).mpr (Or.inl rfl),sub (P.inside _),sub (P.inside _)⟩

lemma allVisits (P : Pentagon G V c) (a : Fin n) :
    ∑ i, visit G (side c i) a = 2 * ((hits G c a).card:ℝ) := by
  let f := fun i => if G.Adj a (c i) then (1:ℝ) else 0
  have point (i) : visit G (side c i) a = f i + f (i+1) := by
    have ne := ((P.cycle i (i+1)).mpr (Or.inl rfl)).ne
    have eq : (side c i).toFinset = {c i,c (i+1)} := by ext; simp [side]
    unfold visit
    rw [eq,sum_insert (by simpa using ne),sum_singleton]
  have rot : ∑ i, f (i+1) = ∑ i, f i := Equiv.sum_comp (Equiv.addRight 1) f
  simp_rw [point]
  rw [sum_add_distrib,rot,← two_mul]
  unfold f
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rfl

lemma average (F : Frames G V c C) (w : Flow n) :
    (∑ k, ∑ i, pay G (side (C k) i) w) = 2 * baseUse G C w := by
  have frame (k) : (∑ i, pay G (side (C k) i) w) =
      2 * ((hits G (C k) w.i).card:ℝ) * w.u +
      2 * ((hits G (C k) w.j).card:ℝ) * (w.v-w.f) := by
    unfold pay
    rw [sum_add_distrib,← sum_mul,← sum_mul,allVisits (F.valid k),allVisits (F.valid k)]
  simp_rw [frame]
  rw [sum_add_distrib,← sum_mul,← sum_mul,← mul_sum,← mul_sum]
  unfold baseUse HuFive.count
  ring

lemma extract (F : Frames G V c C) (sub : V ⊆ J)
    (bound : 25*(∑ t ∈ T, (r t).z) ≤ (∑ t ∈ T, baseUse G C (r t)) + 25*222783) :
    ∃ e ∈ inside G J, 2 * (∑ t ∈ T, (r t).z) ≤ (∑ t ∈ T, pay G e (r t)) + 445656 := by
  by_contra! h
  have quick (k i) := h _ (sideIn (F.valid k) sub i)
  have bd (k) := sum_le_sum (s:=univ) (fun i _ => (quick k i).le)
  have all := sum_le_sum (s:=univ) (fun k _ => bd k)
  have eq : (∑ k, ∑ i, ∑ t ∈ T, pay G (side (C k) i) (r t)) =
      2 * ∑ t ∈ T, baseUse G C (r t) := by
    rw [mul_sum]
    simp_rw [← average F]
    rw [sum_comm (s:=T)]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at all
  rw [eq] at all
  push_cast at all
  linarith only [all,bound]


theorem pentagonWitness (hx : feasible G x) (A : Finset (Fin n))
    (sep : separated G J (star (inside G A) x)) (h : IM.one G J)
    (sub : V ⊆ J) (P : Pentagon G V c)
    (good : ∀ t ∈ T, (r t).good G V (star (inside G A) x))
    (fit : ∀ i, (∑ t ∈ T, (r t).atV i) ≤ 1) :
    ∃ e ∈ inside G J, 2 * (∑ t ∈ T, (r t).z) ≤ (∑ t ∈ T, pay G e (r t)) + 445656 := by
  let L := star (inside G A) x
  have bd := boundOne h sub
  obtain ⟨C,F⟩ := five bd P
  obtain ⟨q,qn,qs,cover⟩ := surcharge hx bd P
  obtain ⟨t,tn,ts,large⟩ := reserve hx A sep h sub F
  have cover' (a b) (ab : Next G V c a b) : L a + L b - 1 ≤ q b := by
    unfold L
    linarith only [lowerStar hx A a,lowerStar hx A b,cover a b ab]
  have bound := sum_le_sum (s:=T) fun i hi => localRow F sub (good i hi) q t qn tn cover' large
  let p := fun i => 25*q i+t i
  have cap := collect good fit p (fun i => by unfold p; linarith only [qn i,tn i])
  unfold p at cap
  rw [sum_add_distrib,← mul_sum] at cap
  rw [sum_add_distrib,← mul_sum] at bound
  apply extract F sub
  linarith only [bound,cap,qs,ts]


end
end HuBridge

-- Private source: xUniform
/- GearoidDC with Codex. The two non-pentagon alternatives from Input §A.
   Use unnormalised finite sums throughout. -/
namespace IMGap
open IM Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {J C : Finset (Fin n)}
    {R : Type} {T : Finset R} {r : R → Flow n} {L : Fin n → ℝ}

def Wins (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) (T : Finset R) (r : R → Flow n) :=
  ∃ e ∈ inside G J, 2 * (∑ t ∈ T, (r t).z) ≤ (∑ t ∈ T, pay G e (r t)) + 445656

lemma two_scores (p : Fin n → ℝ) (Z : ℝ) (d : 2 ≤ C.card)
    (tot : C.card * Z ≤ ∑ a ∈ C, p a) :
    ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ 2 * Z ≤ p a + p b := by
  obtain ⟨a,ha,top⟩ := C.exists_max_image p (card_pos.mp (by omega))
  have card : (C.erase a).card + 1 = C.card := card_erase_add_one ha
  obtain ⟨b,hb,second⟩ := (C.erase a).exists_max_image p (card_pos.mp (by omega))
  have bc := (mem_erase.mp hb).2
  refine ⟨a,ha,b,bc,(mem_erase.mp hb).1.symm,?_⟩
  have est := sum_le_sum second
  rw [sum_const,nsmul_eq_mul] at est
  rw [← add_sum_erase _ _ ha] at tot
  have c : ((C.erase a).card : ℝ) + 1 = C.card := by exact_mod_cast card
  have g : (2 : ℝ) ≤ C.card := by exact_mod_cast d
  by_contra! h
  linarith only [tot,est,congrArg (fun z : ℝ => z*p b) c,
    mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr (top b bc)),
    mul_lt_mul_of_pos_left h (show (0:ℝ) < C.card by linarith)]

def point (G : SimpleGraph (Fin n)) (a : Fin n) (w : Flow n) : ℝ :=
  (if G.Adj w.i a then (1:ℝ) else 0)*w.u +
  (if G.Adj w.j a then (1:ℝ) else 0)*(w.v-w.f)

lemma pay_pair {a b : Fin n} (adj : G.Adj a b) (w : Flow n) :
    pay G s(a,b) w = point G a w + point G b w := by
  have eq : s(a,b).toFinset = {a,b} := by ext; simp
  unfold pay visit point
  rw [eq,sum_insert (by simpa using adj.ne),sum_singleton,
    sum_insert (by simpa using adj.ne),sum_singleton]
  ring

lemma balanced_wins (b : Balanced G J) (good : ∀ t ∈ T, (r t).good G J L) :
    Wins G J T r := by
  obtain ⟨C,⟨sub,cl,_⟩,d,meet⟩ := b
  let p := fun a => ∑ t ∈ T, point G a (r t)
  have hits (i) : (∑ a ∈ C, if G.Adj i a then (1:ℝ) else 0) = (contacts G C i).card := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  have tot : C.card * (∑ t ∈ T, (r t).z) ≤ ∑ a ∈ C, p a := by
    unfold p
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro t ht
    obtain ⟨e,_,z,_,u,v,_⟩ := good t ht
    obtain ⟨adj,i,j⟩ := pairIn.mp e
    unfold point
    rw [sum_add_distrib,← sum_mul,← sum_mul,hits,hits]
    have m : (C.card : ℝ) ≤ (contacts G C (r t).i).card + (contacts G C (r t).j).card :=
      by exact_mod_cast meet _ i _ j adj
    apply (mul_le_mul_of_nonneg_right m z).trans
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left u (by positivity))
      (mul_le_mul_of_nonneg_left (by linarith only [v]) (by positivity))
  obtain ⟨a,ha,b,hb,ne,bound⟩ := two_scores p _ d tot
  have ab := cl _ ha _ hb ne
  refine ⟨_,pairIn.mpr ⟨ab,sub ha,sub hb⟩,?_⟩
  simp_rw [pay_pair ab,sum_add_distrib]
  exact bound.trans (le_add_of_nonneg_right (by norm_num))

lemma prism_wins (b : Prism G J) (good : ∀ t ∈ T, (r t).good G J L) :
    Wins G J T r := by
  obtain ⟨c,d,e,cover⟩ := b
  have tot (t) (ht : t ∈ T) : 6*(r t).z ≤ ∑ i, pay G s(c i,d i) (r t) := by
    obtain ⟨edge,_,z,_,u,v,_⟩ := good t ht
    obtain ⟨_,i,j⟩ := pairIn.mp edge
    unfold pay
    rw [sum_add_distrib,← sum_mul,← sum_mul]
    linarith only [u,v,mul_le_mul_of_nonneg_right (cover _ i) (z.trans u),
      mul_le_mul_of_nonneg_right (cover _ j) (show 0 ≤ (r t).v-(r t).f by linarith only [v,z])]
  have lb := sum_le_sum tot
  rw [← mul_sum,sum_comm] at lb
  unfold Wins
  by_contra! h
  have ub := sum_le_sum (s:=univ) fun i _ => (h _ (e i)).le
  rw [sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at ub
  push_cast at ub
  linarith only [lb,ub]

end
end IMGap

-- Private source: Finish
/- Private integration for GearoidDC with Codex. Link IM.structural to
   the Phase 7 pentagon interface, retain the original star labels and
   restrict only the support of private atoms. -/
namespace IMJoin
open Finset IM OMA.S_arxiv_1812_05930
noncomputable section
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {J V : Finset (Fin n)}
    {c : Fin 5 → Fin n} {a b : Fin n}

lemma ring_to_frame (s : Ring5 G V c) : IMCorrection.Pentagon G V c := by
  obtain ⟨sub,along,across,dom⟩ := s
  have rule : ∀ i j : Fin 5, i = j ∨ j=i+1 ∨ i=j+1 ∨ j=i+2 ∨ i=j+2 := by decide
  have cycle (i j) : G.Adj (c i) (c j) ↔ IMCorrection.cyc i j := by
    constructor
    · intro adj
      rcases rule i j with eq|e|e|e|e
      · exact (adj.ne (congrArg c eq)).elim
      · exact Or.inl e
      · exact Or.inr e
      · rw [e] at adj
        exact (across i adj).elim
      · rw [e] at adj
        exact (across j adj.symm).elim
    · rintro (e|e)
      · rw [e]; exact along i
      · rw [e]; exact (along j).symm
  refine ⟨sub,?_,cycle,dom⟩
  intro i j eq
  have diff : ∀ i j : Fin 5, i ≠ j → ∃ k, IMCorrection.cyc i k ∧ ¬ IMCorrection.cyc j k := by decide
  by_contra ne
  obtain ⟨k,yes,no⟩ := diff i j ne
  have hit := (cycle i k).mpr yes
  rw [eq] at hit
  exact no ((cycle j k).mp hit)

lemma one_iff : IM.one G V ↔ IMCorrection.bounded G V 1 := by
  constructor
  · intro h M hm sub
    exact h M (fun e he => memIn.mpr ⟨hm.1 he, sub e he⟩) hm
  · intro h M sub hm
    exact h M hm (fun e he => (memIn.mp (sub he)).2)

lemma live_support (G : SimpleGraph (Fin n)) (J : Finset (Fin n)) :
    ∃ V ⊆ J, Live G V ∧ inside G V = inside G J := by
  let V := J.filter fun i => ∃ j ∈ J, G.Adj i j
  have sub : V ⊆ J := filter_subset ..
  have both (i j) (ii : i ∈ J) (jj : j ∈ J) (ij : G.Adj i j) :
      i ∈ V ∧ j ∈ V :=
    ⟨mem_filter.mpr ⟨ii,j,jj,ij⟩,mem_filter.mpr ⟨jj,i,ii,ij.symm⟩⟩
  refine ⟨V,sub,?_,Subset.antisymm (monoIn sub) ?_⟩
  · intro i hi
    obtain ⟨ii,j,jj,ij⟩ := mem_filter.mp hi
    exact ⟨j,(both _ _ ii jj ij).2,ij⟩
  · intro e he
    induction e using Sym2.inductionOn with
    | _ i j =>
      obtain ⟨ij,ii,jj⟩ := pairIn.mp he
      exact pairIn.mpr ⟨ij,both _ _ ii jj ij⟩

/-- All three structural branches for a single private graph. -/
theorem witness : IM.Witness := by
  classical
  intro n G x hx A J ja sep h ne R T r good fit
  obtain ⟨V,sub,live,eq⟩ := live_support G J
  have hv : IM.one G V := by
    unfold IM.one
    rw [eq]
    exact h
  have nv : (inside G V).Nonempty := by rwa [eq]
  have g : ∀ t ∈ T, (r t).good G V (star (inside G A) x) := by
    intro t ht
    unfold Flow.good
    rw [eq]
    exact good t ht
  rcases structural hv live nv with ⟨c,ring⟩|balanced|prism
  · exact HuBridge.pentagonWitness hx A sep h sub (ring_to_frame ring) g fit
  · obtain ⟨e,he,b⟩ := IMGap.balanced_wins balanced g
    exact ⟨e,monoIn sub he,b⟩
  · obtain ⟨e,he,b⟩ := IMGap.prism_wins prism g
    exact ⟨e,monoIn sub he,b⟩
end
end IMJoin

theorem OMA.solution : OMA.R_arxiv_1812_05930_R1.H2 := by
  exact IM.h2_of_witness IMJoin.witness
