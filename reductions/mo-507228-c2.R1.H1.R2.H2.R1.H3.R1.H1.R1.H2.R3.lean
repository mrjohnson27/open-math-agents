import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin

-- Scott Patterson with OpenAI Codex. The divisor and slot lemmas adapt
-- SunReduction, commit 5cb1ddc, crediting @yxchen-leo and @para1lel.
-- The nearest block construction is separated from filling the free slots.
-- The two branches share one twelve-position completion.
open Finset
namespace OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3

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
theorem short_prime {k d r p : ℕ} {i : Fin k} (hr : 0 < r) (h : 
      ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial)
    (hp : p.Prime) (_hlt : p < k) :
    d.factorization p ≤ ((∏ j ∈ univ.erase i, (r+j.val))).factorization p := by
  obtain ⟨j,hji,hmax⟩ := h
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

theorem universal_of_multiples {k d : ℕ} (hm : d ∣ (k-1).factorial)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial) :
    ∀ r : ℕ, 0 < r → ∀ i : Fin k,
      (∀ p : ℕ, p.Prime → p < k → p ∣ d →
        ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p) →
      d ∣ (∏ j ∈ univ.erase i, (r+j.val)) := by
  intro r hr i hi
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hm (Nat.factorial_pos _)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hlt : p < k
    · by_cases hdv : p ∣ d
      · exact short_prime hr (hi p hp hlt hdv) hD hp hlt
      · exact (Nat.factorization_eq_zero_of_not_dvd hdv).le.trans (Nat.zero_le _)
    have hle := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
    have hzero : (k - 1).factorial.factorization p = 0 :=
      Nat.factorization_factorial_eq_zero_of_lt (by have := hp.pos; omega)
    exact hle.trans (hzero.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime d hp).le.trans (Nat.zero_le _)

def H1 : Prop :=
  ∀ n : ℕ, (18:ℕ).factorial ≤ n →
    (∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 18 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (17-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 17 → ∃ j : Fin 18, a j ≠ 0 ∧
        (∀ i : Fin 18, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (17-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (17:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (univ.filter (fun i => a i ≠ 0)).card ≤ 6 ∧
      122*R ≤ 20*B ∧ 20*B ≤ 218*R ∧
      ((¬17 ∣ r ∧ 144000006 ≤ R ∧ R ≤ 563000000) ∨
       (144000006 ≤ R ∧ R ≤ 563000000 ∧
         ∃ t : Fin 18, a t ≠ 0 ∧
          (∀ i : Fin 18, (r+i.val).factorization 17 ≤ (r+t.val).factorization 17) ∧
          17 ^ (t.val.factorial * (17-t.val).factorial).factorization 17 ∣ a t)))

def H2 : Prop :=
  ∀ A : Finset (Fin 18), A.card = 12 → ∀ R B : ℕ,
    144000000 ≤ R → R ≤ 563000000 → 1219*R ≤ 200*B → 200*B ≤ 2181*R →
    ∃ c : Fin 18 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ 149448499200) ∧
      (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val * c i) = B

set_option maxHeartbeats 1200000 in
theorem complete {L U G : ℕ}
    (wide : ∀ A : Finset (Fin 18), A.card = 12 → ∀ R B : ℕ,
      L ≤ R → R ≤ U → 1219*R ≤ 200*B → 200*B ≤ 2181*R →
      ∃ c : Fin 18 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ G) ∧
        (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val * c i) = B)
    (a : Fin 18 → ℕ) (R B : ℕ)
    (ct : (univ.filter (fun i => a i ≠ 0)).card ≤ 6)
    (big : 144000000 ≤ L) (lo : L+6 ≤ R) (hi : R ≤ U)
    (l : 122*R ≤ 20*B) (h : 20*B ≤ 218*R) :
    ∃ f : Fin 18 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ G) ∧
      (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B := by
  let A := univ.filter (fun i => a i = 0)
  have size := card_filter_add_card_filter_not (s := univ) (fun i => a i = 0)
  rw [card_fin] at size
  change A.card + (univ.filter (fun i => a i ≠ 0)).card = 18 at size
  have obtain_fill : ∃ c : Fin 18 → ℕ, (∀ i ∈ A, 0 < c i ∧ c i ∣ G) ∧
      (∑ i ∈ A, c i) = R ∧ (∑ i ∈ A, i.val*c i) = B := by
    obtain ⟨U,sub,u⟩ := exists_subset_card_eq (show 12 ≤ A.card by omega)
    have nb : (A \ U).card ≤ 6 := by rw [card_sdiff_of_subset sub,u]; omega
    have wb : (∑ i ∈ A \ U, i.val) ≤ 102 := by
      have d : (∑ i ∈ A \ U, i.val) ≤ ∑ _i ∈ A \ U, 17 :=
        sum_le_sum fun i _ => show i.val ≤ 17 by omega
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

theorem inner {r : ℕ} (off : ¬17 ∣ r) :
    ∃ t : Fin 18, (∀ i : Fin 18, (r+i.val).factorization 17 ≤ (r+t.val).factorization 17) ∧
      17 ^ (t.val.factorial * (17-t.val).factorial).factorization 17 = 1 := by
  let t : Fin 18 := ⟨17-r%17,by omega⟩
  have h : 0 < t.val ∧ t.val < 17 := by dsimp [t]; omega
  have e : ∀ j : Fin 18, 0 < j.val → j.val < 17 →
      17 ^ (j.val.factorial * (17-j.val).factorial).factorization 17 = 1 := by decide +kernel
  refine ⟨t,?_,e t h.1 h.2⟩
  intro i
  by_cases z : i = t
  · rw [z]
  have no : ¬17 ∣ r+i.val := by
    intro he
    apply z
    apply Fin.ext
    dsimp [t]
    omega
  exact (Nat.factorization_eq_zero_of_not_dvd no).le.trans (Nat.zero_le _)

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1.H2 := by
  intro choose low n hn
  obtain ⟨r,hr,a,R,B,paid,protect,small,em,ct,l,h,case18⟩ := choose n hn
  have other {i : Fin 18} (ha : a i = 0) (p : ℕ) (hp : p.Prime) (hlt : p < 17) :
      ∃ j : Fin 18, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p := by
    obtain ⟨j,hj,mx,_⟩ := protect p hp hlt
    exact ⟨j, fun he => hj (he.symm ▸ ha), mx i⟩
  have finish :
      ∃ f : Fin 18 → ℕ, (∀ i, a i = 0 → 0 < f i ∧ f i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
        (∀ i, a i ≠ 0 → f i = 0) ∧ (∑ i, f i) = R ∧ (∑ i, i.val * f i) = B ∧
        ∃ t : Fin 18, (∀ i : Fin 18, (r+i.val).factorization 17 ≤ (r+t.val).factorization 17) ∧
          17 ^ (t.val.factorial * (17-t.val).factorial).factorization 17 ∣ a t + f t := by
    rcases case18 with ⟨safe,lo,hi⟩ | ⟨lo,hi,t,ht,mx,d⟩
    · obtain ⟨f,pos,zero,mass,moment⟩ := complete low a R B ct (by decide) lo hi l h
      obtain ⟨t,mx,u⟩ := inner safe
      refine ⟨f,?_,zero,mass,moment,t,mx,by rw [u];exact one_dvd _⟩
      intro i ha
      refine ⟨(pos i ha).1,(pos i ha).2.trans ?_⟩
      have hh : ∀ d : Fin 10, 0 < d.val → d.val * 149448499200 ∣ (18:ℕ).factorial := by decide +kernel
      apply universal_of_multiples (k:=18) (d:=149448499200) (by decide) (fun d hd le => hh ⟨d,by omega⟩ hd) _ hr i
      intro p hp hlt dv
      exact other ha p hp (by
        by_contra! zz
        have : p = 17 := by omega
        subst p
        exact (by decide : ¬17 ∣ 149448499200) dv)
    · obtain ⟨f,pos,zero,mass,moment⟩ := complete low a R B ct (by decide) lo hi l h
      refine ⟨f,?_,zero,mass,moment,t,mx,by rw [zero t ht,add_zero];exact d⟩
      intro i ha
      refine ⟨(pos i ha).1,(pos i ha).2.trans ?_⟩
      have hh : ∀ d : Fin 10, 0 < d.val → d.val * 149448499200 ∣ (18:ℕ).factorial := by decide +kernel
      apply universal_of_multiples (k:=18) (d:=149448499200) (by decide) (fun d hd le => hh ⟨d,by omega⟩ hd) _ hr i
      intro p hp hlt _
      by_cases eq : p=17
      · subst p
        exact ⟨t,fun he => ht (he.symm ▸ ha),mx i⟩
      exact other ha p hp (by omega)
  obtain ⟨f,pos,zero,mass,moment,t,mx,d⟩ := finish
  refine ⟨r,hr,fun i => a i + f i,?_,?_,?_,?_⟩
  · intro i
    by_cases ha : a i = 0
    · simpa only [ha,zero_add] using pos i ha
    · simp only [zero i ha,add_zero]
      exact ⟨Nat.pos_of_ne_zero ha,(paid i ha).trans (slotCap_dvd_W i)⟩
  · intro p hp pk
    by_cases e : p=17
    · subst p
      exact ⟨t,mx,d⟩
    obtain ⟨j,hj,z,w⟩ := protect p hp (by omega)
    exact ⟨j,z,by simp only [zero j hj,add_zero]; exact w⟩
  · rw [sum_add_distrib,mass]
    exact small
  · simp only [add_mul,sum_add_distrib,mass]
    simp_rw [mul_comm (a _) (_ : Fin 18).val, mul_comm (f _) (_ : Fin 18).val]
    rw [moment]
    rw [add_mul] at em
    omega

end OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3
