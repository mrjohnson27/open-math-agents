import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin

-- Scott Patterson with OpenAI Codex. The divisor and slot lemmas adapt
-- SunReduction, commit 5cb1ddc, crediting @yxchen-leo and @para1lel.
-- The nearest block construction is separated from filling the free slots.
-- The single-scale rescaling selector is H1. The common divisor
-- and the six distinct maximum owners reduce the rest to H2 and H3.
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2

private lemma slotCap_dvd_W {k t : ℕ} (i : Fin k) :
    (i.val.factorial * (k-1-i.val).factorial) ∣ ∏ j ∈ univ.erase i, (t + j.val) := by
  classical
  let s1 : Finset (Fin k) := univ.filter (fun j : Fin k => j.val < i.val)
  let s2 : Finset (Fin k) := univ.filter (fun j : Fin k => i.val < j.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase i := by
    ext j
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq
      rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h
      have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      omega
  rw [← hunion, Finset.prod_union hdisj]
  apply mul_dvd_mul
  · have hprod1 : ∏ j ∈ s1, (t + j.val) = t.ascFactorial i.val := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : m < k then ⟨m, h⟩ else i)
      · intro m hm
        have hmi : m < i.val := Finset.mem_range.mp hm
        have hmk : m < k := hmi.trans i.isLt
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]
        exact hmi
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k := (Finset.mem_range.mp hm1).trans i.isLt
        have h2 : m2 < k := (Finset.mem_range.mp hm2).trans i.isLt
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        exact heq
      · intro j hj
        have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val, Finset.mem_range.mpr hji, ?_⟩
        simp [j.isLt]
      · intro m hm
        have hmk : m < k := (Finset.mem_range.mp hm).trans i.isLt
        simp [hmk]
    rw [hprod1]
    exact t.factorial_dvd_ascFactorial i.val
  · have hprod2 : ∏ j ∈ s2, (t + j.val) = (t + i.val + 1).ascFactorial (k - 1 - i.val) := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : i.val + 1 + m < k then ⟨i.val + 1 + m, h⟩ else i)
      · intro m hm
        have hmr : m < k - 1 - i.val := Finset.mem_range.mp hm
        have hmk : i.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]
        omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : i.val + 1 + m1 < k := by have := Finset.mem_range.mp hm1; omega
        have h2 : i.val + 1 + m2 < k := by have := Finset.mem_range.mp hm2; omega
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        omega
      · intro j hj
        have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val - i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : i.val + 1 + (j.val - i.val - 1) < k := by omega
        simp only [dif_pos hmk]
        ext; dsimp only; omega
      · intro m hm
        have hmk : i.val + 1 + m < k := by have := Finset.mem_range.mp hm; omega
        simp only [dif_pos hmk]
        omega
    rw [hprod2]
    exact (t + i.val + 1).factorial_dvd_ascFactorial (k - 1 - i.val)

theorem product_identity {k r : ℕ} (hr : 0 < r) (i : Fin k) :
    (r + i.val) * (∏ j ∈ univ.erase i, (r+j.val)) = k.factorial * ((r - 1) + k).choose k := by
  rw [Finset.mul_prod_erase _ (fun j : Fin k => r + j.val) (mem_univ i)]
  rw [Fin.prod_univ_eq_prod_range (fun j => r + j),
    ← Nat.ascFactorial_eq_prod_range, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.sub_add_cancel hr]

private lemma two_multiples {k r q : ℕ} {i j : Fin k} (hij : i ≠ j)
    (hi : q ∣ r + i.val) (hj : q ∣ r + j.val) :
    ∃ s : ℕ, 0 < s ∧ s + q ≤ k ∧ q ∣ r + s - 1 := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hq := Nat.le_of_dvd (show 0 < r + j.val - (r + i.val) by omega) (Nat.dvd_sub hj hi)
    exact ⟨i.val + 1, by omega, by omega, by rw [show r + (i.val + 1) - 1 = r + i.val by omega]; exact hi⟩
  · have hq := Nat.le_of_dvd (show 0 < r + i.val - (r + j.val) by omega) (Nat.dvd_sub hi hj)
    exact ⟨j.val + 1, by omega, by omega, by rw [show r + (j.val + 1) - 1 = r + j.val by omega]; exact hj⟩

private lemma carry {n k s q : ℕ} (hs : 0 < s) (ht : s + q ≤ k)
    (hd : q ∣ n + s) (hq : k < 2*q) : q ≤ k % q + n % q := by
  have h : q ≤ n % q + s := by
    by_contra! h'
    have e := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show s < q by omega), Nat.mod_eq_of_lt h'] at e
    omega
  rw [Nat.mod_eq_sub_mod (show q ≤ k by omega),
    Nat.mod_eq_of_lt (show k - q < q by omega)]
  omega

private lemma carry_factor {r k s p e : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hs : 0 < s) (ht : s + p^e ≤ k) (hd : p^e ∣ r + s - 1)
    (hq : k < 2*p^e) :
    0 < (((r-1)+k).choose k).factorization p := by
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at ht hq
    omega
  have hde : p^e ∣ (r - 1) + s := by rw [show r - 1 + s = r + s - 1 by omega]; exact hd
  let b := Nat.log p (r - 1 + k) + e + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (r - 1 + k) < b by dsimp [b]; omega)]
  apply Finset.card_pos.mpr
  exact ⟨e, mem_filter.mpr ⟨mem_Ico.mpr ⟨he, by dsimp [b]; omega⟩, carry hs ht hde hq⟩⟩

/-- If h*d divides the factorial for every h up to half the length,
then every prime below k occurs to sufficient order in the complement. -/
theorem short_bound {k d r p : ℕ} {i : Fin k} (hr : 0 < r) (h : ∀ p : ℕ, p.Prime → p < k →
      ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial)
    (hp : p.Prime) (hlt : p < k) :
    d.factorization p ≤ ((∏ j ∈ univ.erase i, (r+j.val))).factorization p := by
  obtain ⟨j,hji,hmax⟩ := h p hp hlt
  let e := (r + i.val).factorization p
  have hi : p^e ∣ r + i.val := Nat.ordProj_dvd _ _
  have hj : p^e ∣ r + j.val := (Nat.pow_dvd_pow p hmax).trans (Nat.ordProj_dvd _ _)
  obtain ⟨s,hs,ht,hd⟩ := two_multiples hji hj hi
  have lower (a : ℕ) (ha : p^a ≤ k/2) :
      a + d.factorization p ≤ k.factorial.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), pow_add]
    exact (mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd _ _)).trans
      (hD _ (pow_pos hp.pos _) ha)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  have heq : e + ((∏ j ∈ univ.erase i, (r+j.val))).factorization p =
      k.factorial.factorization p + (((r-1)+k).choose k).factorization p := by
    have eq := congrArg (fun a : ℕ => a.factorization p) (product_identity hr i)
    change ((r + i.val) * (∏ j ∈ univ.erase i, (r+j.val))).factorization p = (k.factorial * ((r-1+k).choose k)).factorization p at eq
    rw [Nat.factorization_mul (by omega) hco.ne', Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne', Finsupp.add_apply,
      Finsupp.add_apply] at eq
    exact eq
  by_cases hb : p^e ≤ k/2
  · have := lower e hb
    omega
  have hc := carry_factor hp hr hs ht hd (by omega)
  have h1 : 0 < e := by
    by_contra! he
    rw [show e = 0 by omega, pow_zero] at ht hb
    omega
  have h2 : p^(e-1) ≤ k/2 := by
    have hmul := Nat.mul_le_mul_left (p^(e-1)) hp.two_le
    rw [← pow_succ, Nat.sub_add_cancel h1] at hmul
    omega
  have := lower _ h2
  omega

/-- The criterion suffices at every free site in every positive block. -/
theorem universal_of_multiples {k d : ℕ} (hm : d ∣ (k-1).factorial)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial) :
    ∀ r : ℕ, 0 < r → ∀ i : Fin k,
      (∀ p : ℕ, p.Prime → p < k →
        ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p) →
      d ∣ (∏ j ∈ univ.erase i, (r+j.val)) := by
  intro r hr i hi
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hm (Nat.factorial_pos _)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hlt : p < k
    · exact short_bound hr hi hD hp hlt
    have hle := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
    have hzero : (k - 1).factorial.factorization p = 0 :=
      Nat.factorization_factorial_eq_zero_of_lt (by have := hp.pos; omega)
    exact hle.trans (hzero.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime d hp).le.trans (Nat.zero_le _)

private lemma half_dvd (k : ℕ) : (Icc 1 (k/2)).lcm (id : ℕ → ℕ) ∣ k.factorial := by
  apply Finset.lcm_dvd
  intro h hh
  obtain ⟨ha,hb⟩ := mem_Icc.mp hh
  exact Nat.dvd_factorial (m := h) ha (by omega)

/-- The lower envelope for free complementary products. -/
theorem free_divisor {r k : ℕ} (hr : 0 < r) (i : Fin k)
    (h : ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
         (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id) ∣
      (∏ j ∈ univ.erase i, (r+j.val)) := by
  refine universal_of_multiples (Nat.gcd_dvd_left _ _) ?_ r hr i h
  intro x hx hy
  have hv : x ∣ (Icc 1 (k/2)).lcm (id : ℕ → ℕ) :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hx,hy⟩)
  exact (mul_dvd_mul hv (dvd_refl _)).trans
    ((Nat.dvd_div_iff_mul_dvd (half_dvd k)).mp (Nat.gcd_dvd_right _ _))

-- The six different owners can be left exactly as they are.
-- The singleton prime parts have total at most 33695.
lemma six_assignment (n : ℕ)
    (hs : ∃ r : ℕ, 0 < r ∧ ∃ J : ℕ → Fin 17,
      (∀ p : ℕ, ∀ i : Fin 17,
        (r+i.val).factorization p ≤ (r+(J p).val).factorization p) ∧
      ((17:ℕ).primesBelow.image J).card = 6 ∧
      ((2*r+16)*50319360 + 0 ≤ 2*n + 0 + 50319360 ∧
       2*n + 0 ≤ (2*r+16)*50319360 + 0 + 50319360)) :
    ∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 17 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (16-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 17 → ∃ j : Fin 17, a j ≠ 0 ∧
        (∀ i : Fin 17, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (16-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (16:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (univ.filter (fun i => a i ≠ 0)).card = 6 ∧
      50285000 ≤ R ∧ R ≤ 50320000 ∧ 1498*R ≤ 100*(2*B) ∧ 100*(2*B) ≤ 1702*R := by
  obtain ⟨r,hr,J,hmax,hcard,hlo,hhi⟩ := hs
  let P := (17:ℕ).primesBelow
  have hP : P.card = 6 := by decide
  have inj : Set.InjOn J (↑P : Set ℕ) :=
    Finset.card_image_iff.mp (hcard.trans hP.symm)
  let cap (i : Fin 17) := i.val.factorial * (16-i.val).factorial
  let price (p : ℕ) := p ^ (cap (J p)).factorization p
  let a (i : Fin 17) := ∑ p ∈ P with J p = i, price p
  have ap (p : ℕ) (hp : p ∈ P) : a (J p) = price p := by
    have he : (P.filter fun q => J q = J p) = {p} := by
      ext q
      rw [mem_filter,mem_singleton]
      exact ⟨fun h => inj h.1 hp h.2, fun h => by subst q; exact ⟨hp,rfl⟩⟩
    simp only [a,he,sum_singleton]
  have pos (p : ℕ) (hp : p ∈ P) : a (J p) ≠ 0 := by
    rw [ap p hp]
    exact pow_ne_zero _ (Nat.mem_primesBelow.mp hp).2.ne_zero
  have supp : (univ.filter fun i => a i ≠ 0) = P.image J := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image]
    constructor
    · intro hi
      by_contra h
      have he : (P.filter fun p => J p = i) = ∅ := by
        ext p
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun ht => h ⟨p,ht.1,ht.2⟩
      exact hi (by simp only [a,he,sum_empty])
    · rintro ⟨p,hp,rfl⟩
      exact pos p hp
  have hm : (∑ i, a i) ≤ 33695 := by
    change (∑ i, ∑ p ∈ P with J p = i, price p) ≤ _
    rw [sum_fiberwise P J price]
    let e (p : ℕ) := if p = 2 then 15 else if p = 3 then 6 else
                      if p = 5 then 3 else if p = 7 then 2 else 1
    have limit : ∀ p ∈ P, ¬ p^(e p+1) ∣ (16:ℕ).factorial := by decide
    have total : (∑ p ∈ P, p^(e p)) ≤ 33695 := by decide
    refine (sum_le_sum ?_).trans total
    intro p hp
    have le : (cap (J p)).factorization p ≤ e p := by
      by_contra! h
      apply limit p hp
      exact (pow_dvd_pow p h).trans ((Nat.ordProj_dvd (cap (J p)) p).trans
        (Nat.factorial_mul_factorial_dvd_factorial (show (J p).val ≤ 16 by omega)))
    exact Nat.pow_le_pow_right (Nat.mem_primesBelow.mp hp).2.pos le
  have hj : (∑ i, i.val * a i) ≤ 16*(∑ i, a i) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (show i.val ≤ 16 by omega)
  let R := 50319360 - (∑ i, a i)
  let B := n - 50319360*r - (∑ i, i.val*a i)
  have hR : (∑ i, a i) + R = 50319360 := by dsimp [R]; omega
  refine ⟨r,hr,a,R,B,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (supp ▸ (show i ∈ univ.filter (fun j => a j ≠ 0) from
      mem_filter.mpr ⟨mem_univ _,hi⟩))
    rw [ap p hp]
    exact Nat.ordProj_dvd (cap (J p)) p
  · intro p hp hlt
    have hmem : p ∈ P := Nat.mem_primesBelow.mpr ⟨hlt,hp⟩
    exact ⟨J p,pos p hmem,hmax p,by rw [ap p hmem]⟩
  · rw [hR]
    decide
  · rw [hR]
    dsimp [B]
    omega
  · rw [supp]
    exact hcard
  · dsimp [B]
    omega

def H1 : Prop :=
  ∀ n : ℕ, (17:ℕ).factorial ≤ n →
    (∃ r : ℕ, 0 < r ∧ ∃ J : ℕ → Fin 17,
      (∀ p : ℕ, ∀ i : Fin 17,
        (r+i.val).factorization p ≤ (r+(J p).val).factorization p) ∧
      ((17:ℕ).primesBelow.image J).card = 6 ∧
      ((2*r+16)*50319360 + 0 ≤ 2*n + 0 + 50319360 ∧
       2*n + 0 ≤ (2*r+16)*50319360 + 0 + 50319360)) ∨
    (∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 17 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (16-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 17 → ∃ j : Fin 17, a j ≠ 0 ∧
        (∀ i : Fin 17, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (16-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (16:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (univ.filter (fun i => a i ≠ 0)).card ≤ 5 ∧
      1500000 ≤ R ∧ R ≤ 179400000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 21*R)

def H2 : Prop :=
  ∀ A : Finset (Fin 17), A.card = 11 → ∀ R B : ℕ,
    50285000 ≤ R → R ≤ 50320000 → 1498*R ≤ 200*B → 200*B ≤ 1702*R →
    ∃ c : Fin 17 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 24908083200) ∧
      (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val * c i) = B

def H3 : Prop :=
  ∀ A : Finset (Fin 17), A.card = 12 → ∀ R B : ℕ,
    1499990 ≤ R → R ≤ 179400000 → 1099*R ≤ 200*B → 200*B ≤ 2101*R →
    ∃ c : Fin 17 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 24908083200) ∧
      (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val * c i) = B

set_option maxHeartbeats 1200000 in
theorem complete (short : H2) (wide : H3) (a : Fin 17 → ℕ) (R B : ℕ)
    (cond : ((univ.filter (fun i => a i ≠ 0)).card = 6 ∧
      50285000 ≤ R ∧ R ≤ 50320000 ∧ 1498*R ≤ 100*(2*B) ∧ 100*(2*B) ≤ 1702*R) ∨
     ((univ.filter (fun i => a i ≠ 0)).card ≤ 5 ∧
      1500000 ≤ R ∧ R ≤ 179400000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 21*R)) :
    ∃ f : Fin 17 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ 24908083200) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B := by
  let A := univ.filter (fun i => a i = 0)
  have size := card_filter_add_card_filter_not (s := univ) (fun i => a i = 0)
  rw [card_fin] at size
  change A.card + (univ.filter (fun i => a i ≠ 0)).card = 17 at size
  have obtain_fill : ∃ c : Fin 17 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 24908083200) ∧
      (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val*c i) = B := by
    rcases cond with ⟨ct,lo,hi,l,h⟩|⟨ct,lo,hi,l,h⟩
    · exact short A (by omega) R B lo hi (by omega) (by omega)
    obtain ⟨U,sub,u⟩ := exists_subset_card_eq (show 12 ≤ A.card by omega)
    have nb : (A \ U).card ≤ 5 := by rw [card_sdiff_of_subset sub,u]; omega
    have wb : (∑ i ∈ A \ U, i.val) ≤ 80 := by
      have d : (∑ i ∈ A \ U, i.val) ≤ ∑ _i ∈ A \ U, 16 :=
        sum_le_sum fun i _ => show i.val ≤ 16 by omega
      rw [sum_const,smul_eq_mul] at d
      omega
    obtain ⟨x,px,hx,mx⟩ := wide U u (R-(A \ U).card) (B-(∑ i ∈ A \ U, i.val))
      (by omega) (by omega) (by omega) (by omega)
    let c := fun i => if i ∈ U then x i else 1
    refine ⟨c,?_,?_,?_⟩
    · intro i _
      dsimp [c]
      split
      · exact px i (by assumption)
      · exact ⟨by decide,one_dvd _⟩
    · rw [← sum_sdiff sub]
      have hh : ∑ i ∈ A \ U, c i = ∑ _i ∈ A \ U, 1 :=
        sum_congr rfl fun i hi => if_neg (mem_sdiff.mp hi).2
      have z : ∑ i ∈ U, c i = ∑ i ∈ U, x i := sum_congr rfl fun i hi => if_pos hi
      rw [hh,z,hx,sum_const,smul_eq_mul]
      omega
    · rw [← sum_sdiff sub]
      have hh : ∑ i ∈ A \ U, i.val*c i = ∑ i ∈ A \ U, i.val :=
        sum_congr rfl fun i hi => by simp [c,(mem_sdiff.mp hi).2]
      have z : ∑ i ∈ U, i.val*c i = ∑ i ∈ U, i.val*x i :=
        sum_congr rfl fun i hi => by simp [c,hi]
      rw [hh,z,mx]
      omega
  obtain ⟨c,pc,hc,mc⟩ := obtain_fill
  refine ⟨fun i => if a i = 0 then c i else 0,?_,?_,?_,?_⟩
  · intro i hi
    simp only [if_pos hi]
    exact pc i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  · exact fun i hi => if_neg hi
  · rw [← sum_filter]
    exact hc
  · simp only [mul_ite,mul_zero,← sum_filter]
    exact mc

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1.H1 := by
  intro choose short wide n hn
  have combine : ∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 17 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (16-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 17 → ∃ j : Fin 17, a j ≠ 0 ∧
        (∀ i : Fin 17, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (16-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (16:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (((univ.filter (fun i => a i ≠ 0)).card = 6 ∧
        50285000 ≤ R ∧ R ≤ 50320000 ∧ 1498*R ≤ 100*(2*B) ∧ 100*(2*B) ≤ 1702*R) ∨
       ((univ.filter (fun i => a i ≠ 0)).card ≤ 5 ∧
        1500000 ≤ R ∧ R ≤ 179400000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 21*R)) := by
    rcases choose n hn with six|regular
    · obtain ⟨r,hr,a,R,B,p,q,u,v,w⟩ := six_assignment n six
      exact ⟨r,hr,a,R,B,p,q,u,v,Or.inl w⟩
    · obtain ⟨r,hr,a,R,B,p,q,u,v,w⟩ := regular
      exact ⟨r,hr,a,R,B,p,q,u,v,Or.inr w⟩
  obtain ⟨r,hr,a,R,B,paid,protect,small,em,inside⟩ := combine
  obtain ⟨f,pos,zero,mass,moment⟩ := complete short wide a R B inside
  have valid : ∀ i : Fin 17, 0 < a i + f i ∧
      a i + f i ∣ ∏ j ∈ univ.erase i, (r+j.val) := by
    intro i
    by_cases ha : a i = 0
    · rw [ha, zero_add]
      refine ⟨(pos i ha).1, (pos i ha).2.trans ?_⟩
      have G : Nat.gcd (17-1:ℕ).factorial
          ((17:ℕ).factorial / (Icc 1 (17/2:ℕ)).lcm id) = 24908083200 := by decide +kernel
      rw [← G]
      apply free_divisor hr i
      intro p hp pk
      obtain ⟨j,hj,mx,_⟩ := protect p hp pk
      exact ⟨j, fun h => hj (h.symm ▸ ha), mx i⟩
    · rw [zero i ha,add_zero]
      exact ⟨Nat.pos_of_ne_zero ha,(paid i ha).trans (slotCap_dvd_W i)⟩
  refine ⟨r,hr,fun i => a i + f i, valid, ?_, ?_, ?_⟩
  · intro p hp pk
    obtain ⟨j,hj,mx,d⟩ := protect p hp pk
    exact ⟨j,mx,by simp only [zero j hj,add_zero]; exact d⟩
  · rw [sum_add_distrib,mass]
    exact small
  · simp only [add_mul,sum_add_distrib,mass]
    simp_rw [mul_comm (a _) (_ : Fin 17).val, mul_comm (f _) (_ : Fin 17).val]
    rw [moment]
    rw [add_mul] at em
    omega
end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2
