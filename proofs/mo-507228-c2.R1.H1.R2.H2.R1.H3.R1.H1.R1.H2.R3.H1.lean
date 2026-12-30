import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases
-- Scott Patterson with OpenAI Codex. Length 18 selection via fifteen
-- fixed anchor payments and conditional choices of maximizing owners.
open Finset
namespace Scale18
def cap (k i : ℕ) := i.factorial * (k-1-i).factorial
def key (k : ℕ) (b : Finset ℕ) := ∏ p ∈ b, p ^ ((k-1).factorial.factorization p)
def price (k i : ℕ) (b : Finset ℕ) := Nat.gcd (cap k i) (key k b)
def gap (a b : ℕ) := (a-b)+(b-a)
def allowed (k j a p e : ℕ) : Prop :=
  if a = j then
    Nat.log p k ≤ e ∧ (p ^ Nat.log p k ≤ max j (k-1-j) → Nat.log p k < e)
  else p^e ∣ gap a j ∧ (e < Nat.log p k → ¬ p^(e+1) ∣ gap a j)

def small := (17:ℕ).primesBelow
def large := (18:ℕ).primesBelow
theorem six : small.card = 6 := by decide +kernel
theorem seven : large.card = 7 := by decide +kernel
theorem big : large = insert 17 small := by decide +kernel
theorem sub : small ⊆ large := by rw [big]; exact subset_insert ..
theorem full18 : ∀ p ∈ large, 11 ≤ p ^ ((17:ℕ).factorial.factorization p) := by decide +kernel
structure Book where
  site : ℕ → Fin 18
  P : Finset ℕ
def own (J : Book) := J.P.image J.site
def bill (J : Book) (i : Fin 18) := J.P.filter (fun p => J.site p = i)
def cost (J : Book) (i : Fin 18) := price 18 i.val (bill J i)
def paid (J : Book) (i : Fin 18) := if i ∈ own J then cost J i else 0
def full (J : Book) (i : Fin 18) := key 18 (bill J i)
def Peak (J : Book) (i : Fin 18) :=
  i ∈ own J ∧ ∀ j ∈ own J, cost J j ≤ cost J i

section
variable {J : Book} {i j : Fin 18}
set_option maxHeartbeats 2800000 in
theorem listed (hi : i ∈ own J) : (bill J i).Nonempty := by
  obtain ⟨p,hp,ep⟩ := mem_image.mp hi
  exact ⟨p,mem_filter.mpr ⟨hp,ep⟩⟩

set_option maxHeartbeats 2800000 in
theorem boxpos (k i : ℕ) : 0 < cap k i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

set_option maxHeartbeats 2800000 in
theorem costpos (J : Book) (i : Fin 18) : 0 < cost J i :=
  Nat.gcd_pos_of_pos_left _ (boxpos 18 i.val)

-- Prime-power subproducts, following SunOwners.
set_option maxHeartbeats 2800000 in
theorem subprod (s : Finset ℕ) {m : ℕ} (h : 0 < m) :
    (∏ p ∈ s, p^m.factorization p) ∣ m := by
  let t := s ∪ m.primeFactors
  have sub : m.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ m.factorization p = m := by
    calc
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = m := (Nat.prod_primeFactors_pow_factorization h.ne').symm
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ m.factorization p)
    subset_union_left).trans hprod.dvd

set_option maxHeartbeats 2800000 in
theorem keypos (k : ℕ) (b : Finset ℕ) : 0 < key k b :=
  Nat.pos_of_dvd_of_pos (subprod b (Nat.factorial_pos _)) (Nat.factorial_pos _)

set_option maxHeartbeats 2800000 in
theorem charge_dvd (J : Book) {p : ℕ} (hp : p ∈ J.P) :
    p ^ (cap 18 (J.site p).val).factorization p ∣ cost J (J.site p) := by
  have le : (cap 18 (J.site p).val).factorization p ≤ (18-1).factorial.factorization p :=
    (Nat.factorization_le_iff_dvd (boxpos 18 (J.site p).val).ne' (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_mul_factorial_dvd_factorial (show (J.site p).val ≤ 18-1 by omega)) p
  exact Nat.dvd_gcd (Nat.ordProj_dvd _ _) ((pow_dvd_pow p le).trans
    (Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)))

theorem get_peak (J : Book) (ht : 2 ∈ J.P) : ∃ i, Peak J i :=
  exists_max_image (own J) (cost J) ⟨J.site 2,mem_image_of_mem J.site ht⟩

theorem bill_count (i : Fin 18) (J : Book) :
    ((own J).erase i).card ≤ J.P.card-(bill J i).card := by
  have sb : (own J).erase i ⊆ (J.P \ bill J i).image J.site := by
    intro a ha
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,fun h => ne (mem_filter.mp h).2⟩)
  have eq := card_sdiff_add_card_eq_card (filter_subset (fun p => J.site p = i) J.P)
  exact (card_le_card sb).trans (card_image_le.trans (by unfold bill;omega))
theorem all_full (J : Book) : ∏ i ∈ own J, full J i = key 18 J.P := by
  exact prod_fiberwise_of_maps_to
      (show ∀ p ∈ J.P, J.site p ∈ own J from fun p hp => mem_image_of_mem J.site hp)
      (fun p => p^((17:ℕ).factorial.factorization p))
set_option maxHeartbeats 2800000 in
theorem full_le {α : Type} (f : α → ℕ) (s : Finset α)
    (h : ∀ a ∈ s, 11 ≤ f a) : ∑ a ∈ s, f a ≤ ∏ a ∈ s, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s na ih =>
    rw [sum_insert na,prod_insert na]
    have fa := h _ (mem_insert_self a s)
    have fs : ∀ b ∈ s, 11 ≤ f b := fun b hb => h _ (mem_insert_of_mem hb)
    rcases s.eq_empty_or_nonempty with rfl|⟨b,hb⟩
    · simp
    have ps : 11 ≤ ∏ x ∈ s, f x := (fs b hb).trans
      (Nat.le_of_dvd (Finset.prod_pos (fun x hx => by have := fs x hx;omega))
        (dvd_prod_of_mem f hb))
    have hsum := ih fs
    nlinarith

theorem fee_limit {a : Fin 18} {Q : Finset ℕ} (ha : a ∈ own J)
    (hQ : Q ⊆ bill J a) (incl : J.P ⊆ large) :
    ∑ i ∈ (own J).erase a, cost J i ≤ key 18 J.P / key 18 Q := by
  let t := (own J).erase a
  have ub : ∀ j ∈ t, 11 ≤ full J j := by
    intro j hj
    obtain ⟨q,hm⟩ := listed (mem_erase.mp hj).2
    exact (full18 q (incl (mem_filter.mp hm).1)).trans
      (Nat.le_of_dvd (keypos _ _) (dvd_prod_of_mem _ hm))
  have su : ∑ i ∈ t, cost J i ≤ ∑ j ∈ t, full J j :=
    sum_le_sum fun j _ => Nat.le_of_dvd (keypos _ _) (Nat.gcd_dvd_right _ _)
  have le : key 18 Q ≤ full J a :=
    Nat.le_of_dvd (keypos _ _) (Finset.prod_dvd_prod_of_subset _ _ _ hQ)
  apply (Nat.le_div_iff_mul_le (keypos _ _)).mpr
  rw [mul_comm]
  refine (Nat.mul_le_mul le (su.trans (full_le _ _ ub))).trans ?_
  exact (mul_prod_erase _ _ ha).le.trans (all_full J).le

end
def deviation (K i : ℕ) := gap (2*i) K
def Maxima {k : ℕ} (r : ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k,
    (r+i.val).factorization p ≤ (r+(J p).val).factorization p

set_option maxHeartbeats 2800000 in
theorem choose_max {k : ℕ} (r : ℕ) (hk : 0 < k) : ∃ J : ℕ → Fin k, Maxima r J := by
  have n : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,hk⟩,mem_univ _⟩
  have ex (p : ℕ) : ∃ j : Fin k, ∀ i : Fin k,
      (r+i.val).factorization p ≤ (r+j.val).factorization p := by
    obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) n
    exact ⟨j,fun i => hj i (mem_univ _)⟩
  exact ⟨fun p => (ex p).choose, fun p => (ex p).choose_spec⟩

variable {k r p a : ℕ} {J : ℕ → Fin k} {f : ℕ → ℕ}

def Pref (r : ℕ) (f : ℕ → ℕ) (J : ℕ → Fin k) : Prop :=
  ∀ p : ℕ, ∀ i : Fin k, f i.val < f (J p).val →
    (r+i.val).factorization p < (r+(J p).val).factorization p

set_option maxHeartbeats 2800000 in
theorem prefer (r : ℕ) (f : ℕ → ℕ) (pk : 0 < k) :
    ∃ J : ℕ → Fin k, Maxima r J ∧ Pref r f J := by
  obtain ⟨B,hB⟩ := choose_max r pk
  let x := fun p (i : Fin k) => (r+i.val).factorization p
  have ex (p : ℕ) : ∃ j : Fin k,
      (∀ i, x p i ≤ x p j) ∧ (∀ i : Fin k, f i.val < f j.val → x p i < x p j) := by
    let U := univ.filter (fun i => x p i = x p (B p))
    have ne : U.Nonempty := ⟨B p,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    obtain ⟨j,hj,least⟩ := exists_min_image U (fun i => f i.val) ne
    have eq := (mem_filter.mp hj).2
    have h (i) : x p i ≤ x p j := (hB p i).trans eq.ge
    refine ⟨j,h,fun i l => lt_of_le_of_ne (h i) ?_⟩
    intro e
    exact l.not_ge (least i (mem_filter.mpr ⟨mem_univ _,e.trans eq⟩))
  exact ⟨fun p => (ex p).choose,fun p => (ex p).choose_spec.1,
    fun p => (ex p).choose_spec.2⟩

set_option maxHeartbeats 2800000 in
theorem among {H : ℕ} (pos : 0 < H) (le : H ≤ k) (r : ℕ) :
    ∃ j : Fin k, H ∣ r+j.val := by
  by_cases d : r%H = 0
  · exact ⟨⟨0,by omega⟩, Nat.dvd_of_mod_eq_zero d⟩
  have b := Nat.mod_lt r pos
  refine ⟨⟨H-r%H,by omega⟩,r/H+1,?_⟩
  change r+(H-r%H) = _
  rw [Nat.mul_add,Nat.mul_one]
  have e := Nat.mod_add_div r H
  omega

set_option maxHeartbeats 2800000 in
theorem gets_from (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J) (i : Fin k)
    (div : p^a ∣ r+i.val) : p^a ∣ r+(J p).val :=
  (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mpr
    (((hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp div).trans (mx p i))

set_option maxHeartbeats 2800000 in
theorem gets_power (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (le : p^a ≤ k) : p^a ∣ r+(J p).val := by
  obtain ⟨i,hi⟩ := among (pow_pos hp.pos _) le r
  exact gets_from hr hp mx i hi

set_option maxHeartbeats 2800000 in
theorem gets_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r f J) (le : p^a ≤ k)
    (other : ∃ i : Fin k, f i.val < f (J p).val ∧
      (i.val = (J p).val+p^a ∨ (J p).val = i.val+p^a)) :
    p*p^a ∣ r+(J p).val := by
  obtain ⟨i,less,e⟩ := other
  have dv := gets_power hr hp mx le
  have d : p^a ∣ r+i.val := by
    rcases e with e|e
    · rw [e,← Nat.add_assoc]
      exact dvd_add dv (dvd_refl _)
    · rw [e,← Nat.add_assoc] at dv
      exact (Nat.dvd_add_iff_left (dvd_refl _)).mpr dv
  have t := (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp d
  rw [mul_comm,← pow_succ]
  exact (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mpr
    (t.trans_lt (pick p i less))

def against (j x : ℕ) := if j=x then 1 else 0

set_option maxHeartbeats 2800000 in
theorem center_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r (deviation (k-1)) J) (le : p^a ≤ k)
    (far : p^a < deviation (k-1) (J p).val) : p*p^a ∣ r+(J p).val := by
  apply gets_more hr hp mx pick le
  have pp := pow_pos hp.pos a
  unfold deviation gap at *
  by_cases b : 2*(J p).val ≤ k-1
  · refine ⟨⟨(J p).val+p^a,by omega⟩,?_,Or.inl rfl⟩
    dsimp only
    omega
  · refine ⟨⟨(J p).val-p^a,by omega⟩,?_,Or.inr ?_⟩ <;> dsimp only <;> omega

set_option maxHeartbeats 2800000 in
theorem against_more (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J)
    (pick : Pref r (against (J p).val) J) (le : p^a ≤ k)
    (near : p^a ≤ max (J p).val (k-1-(J p).val)) : p*p^a ∣ r+(J p).val := by
  apply gets_more hr hp mx pick le
  have pp := pow_pos hp.pos a
  by_cases b : p^a ≤ (J p).val
  · refine ⟨⟨(J p).val-p^a,by omega⟩,?_,Or.inr ?_⟩
    · simp [against, show (J p).val ≠ (J p).val-p^a by omega]
    · dsimp only
      omega
  · refine ⟨⟨(J p).val+p^a,by omega⟩,?_,Or.inl rfl⟩
    simp [against,hp.ne_zero]

set_option maxHeartbeats 2800000 in
theorem gap_dvd {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (hj : a ∣ m*(r+j)) :
    a ∣ m*gap i j := by
  unfold gap
  rw [Nat.mul_add]
  apply dvd_add
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hi hj
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hj hi

set_option maxHeartbeats 2800000 in
theorem gap_back {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (d : a ∣ m*gap i j) :
    a ∣ m*(r+j) := by
  by_cases ord : i ≤ j
  · rw [show gap i j = j-i by unfold gap;omega] at d
    rw [show r+j = (r+i)+(j-i) by omega,Nat.mul_add]
    exact dvd_add hi d
  · rw [show gap i j = i-j by unfold gap;omega] at d
    rw [show r+i = (r+j)+(i-j) by omega,Nat.mul_add] at hi
    exact (Nat.dvd_add_iff_left d).mpr hi


set_option maxHeartbeats 2800000 in
theorem at_distance (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J) (j : Fin k) :
    p^((r+j.val).factorization p) ∣ gap (J p).val j.val := by
  have d := Nat.ordProj_dvd (r+j.val) p
  have h := gets_from hr hp mx j d
  simpa only [one_mul] using gap_dvd (m:=1) (by simpa only [one_mul] using h :
    p^((r+j.val).factorization p) ∣ 1*(r+(J p).val))
    (by simpa only [one_mul] using d : p^((r+j.val).factorization p) ∣ 1*(r+j.val))

set_option maxHeartbeats 2800000 in
theorem lower_unique (hr : 0 < r) (hp : p.Prime) (mx : Maxima r J) (j : Fin k)
    (ne : J p ≠ j) :
    p^((r+j.val).factorization p) ≤ max j.val (k-1-j.val) := by
  have hn : (J p).val ≠ j.val := fun h => ne (Fin.ext h)
  exact (Nat.le_of_dvd (by unfold gap;omega : 0 < gap (J p).val j.val)
    (at_distance hr hp mx j)).trans (by unfold gap;omega)

set_option maxHeartbeats 2800000 in
theorem allowed_ok (hr : 0 < r) (mx : Maxima r J) (j : Fin k)
    (pick : Pref r (against j.val) J) (hp : p.Prime) :
    allowed k j.val (J p).val p ((r+j.val).factorization p) := by
  have le : p^Nat.log p k ≤ k := Nat.pow_log_le_self p (by have := j.isLt;omega)
  have h := gets_power hr hp mx le
  unfold allowed
  split
  next eq =>
    have e := Fin.ext eq
    subst j
    refine ⟨(hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp h, fun far => ?_⟩
    apply (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp
    rw [pow_succ,mul_comm]
    exact against_more hr hp mx pick le far
  next _ =>
    refine ⟨at_distance hr hp mx j, ?_⟩
    intro short d
    have h' := (pow_dvd_pow p short).trans h
    have fails := gap_back (m:=1)
      (by simpa only [one_mul] using h' : p^((r+j.val).factorization p+1) ∣ 1*(r+(J p).val))
      (by simpa only [one_mul] using d : p^((r+j.val).factorization p+1) ∣ 1*gap (J p).val j.val)
    rw [one_mul] at fails
    have no := (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp fails
    omega

set_option maxHeartbeats 2800000 in
theorem residue_update {m d y t : ℕ} (hd : 0 < d) (hm : 0 < m) (hy : 0 < y) (ht : 0 < t)
    (eq : d*y=m*t) (p : ℕ) : y.factorization p + d.factorization p - m.factorization p =
      t.factorization p := by
  have e := congrArg (fun a : ℕ => a.factorization p) eq
  rw [Nat.factorization_mul hd.ne' hy.ne',Nat.factorization_mul hm.ne' ht.ne',
    Finsupp.add_apply,Finsupp.add_apply] at e
  omega

open Finset
def Near (K n r S T u v : ℕ) : Prop :=
  (2*r+K)*T + u ≤ 2*n + v + 2*S ∧ 2*n + v ≤ (2*r+K)*T + u + 2*S

set_option maxHeartbeats 2800000 in
theorem rational {K n r S m d i j : ℕ} (hk : 17 ≤ K) (hn : (K+1).factorial ≤ n)
    (cp : Near K n r S S 0 0) (ps : 0 < S) (hm : 0 < m) (hd : 0 < d)
    (div : d ∣ S) (dv : m ∣ r+i)
    (bound : m*(S/d) ≤ K.factorial)
    (fit : 2*S + gap (2*j*(m*(S/d)) + K*S) (K*(m*(S/d)) + 2*i*S) ≤ 17*(m*(S/d))) :
    ∃ t : ℕ, 0 < t ∧ d*(r+i) = m*(t+j) ∧
      Near K n t S (m*(S/d)) (2*j*(m*(S/d)) + K*S) (K*(m*(S/d)) + 2*i*S) := by
  let T := m*(S/d)
  have pt : 0 < T := Nat.mul_pos hm (Nat.div_pos (Nat.le_of_dvd ps div) hd)
  have ss : d*(S/d)=S := Nat.mul_div_cancel' div
  obtain ⟨q,eq⟩ := dvd_mul_of_dvd_right dv d
  have tq : q*T = (r+i)*S := by
    calc
      q*T = m*q*(S/d) := by unfold T;ring
      _ = d*(r+i)*(S/d) := by rw [eq]
      _ = (r+i)*S := by rw [mul_comm d,mul_assoc,ss]
  have big : (K+1)*T ≤ n := by
    rw [Nat.factorial_succ] at hn
    exact (Nat.mul_le_mul_left (K+1) bound).trans hn
  have hq : j < q := by
    by_contra! no
    have b := Nat.mul_le_mul_right T no
    have z : 2*j*T+K*S+2*S ≤ K*T+2*i*S+17*T := by
      unfold gap at fit
      change 2*S + (2*j*T+K*S-(K*T+2*i*S)+(K*T+2*i*S-(2*j*T+K*S))) ≤ 17*T at fit
      omega
    have z' := Nat.mul_le_mul_right T hk
    nlinarith only [cp.2,b,tq,z,z',big,pt]
  let t := q-j
  have qeq : t+j=q := Nat.sub_add_cancel hq.le
  refine ⟨t,Nat.sub_pos_of_lt hq,by rw [qeq,eq],?_⟩
  have eq' : (2*t+K)*T + (2*j*T+K*S) = (2*r+K)*S + (K*T+2*i*S) := by
    rw [← qeq] at tq
    nlinarith only [tq]
  unfold Near
  change (2*t+K)*T + (2*j*T+K*S) ≤ 2*n + (K*T+2*i*S) + 2*S ∧
    2*n + (K*T+2*i*S) ≤ (2*t+K)*T + (2*j*T+K*S) + 2*S
  obtain ⟨u,v⟩ := cp
  omega

def ps : Finset ℕ := {2,3,5,7,11,13,17}
theorem eqps : large = ps := by decide +kernel

structure Bounds where
  lo : ℕ → ℕ
  hi : ℕ → ℕ

def Bounds.holds (s : Bounds) (x : ℕ → ℕ) : Prop :=
  ∀ p ∈ ps, s.lo p ≤ x p ∧ (s.hi p ≠ 0 → x p < s.hi p)

def bonus (i : ℕ) (b : Finset ℕ) (p : ℕ) : Bool :=
  if p = 3 ∨ p = 7 then
    if 2 ∈ b ∧ 5 ∈ b then decide (p^Nat.log p 18 ≤ max i (17-i)) else
    if 2 ∉ b ∧ 5 ∉ b then false else decide (p^Nat.log p 18 < gap (2*i) 17)
  else decide (p^Nat.log p 18 < gap (2*i) 17)

def initialBox (i : ℕ) (b : Finset ℕ) : Bounds :=
  ⟨fun p => if p ∈ b then Nat.log p 18 + (if bonus i b p then 1 else 0) else 0,
   fun p => if p = 17 then 0 else
     if p ∈ b then 0 else Nat.log p (max i (17-i)) + 1⟩

set_option maxHeartbeats 2800000 in
theorem shifted_start {n : ℕ} (hn : (18:ℕ).factorial ≤ n) :
    ∃ r : ℕ, 0 < r ∧ ¬17 ∣ r ∧ Near 17 n r 186048000 186048000 0 0 := by
  have h : 6402373705728000 ≤ n := (show 6402373705728000 ≤ (18:ℕ).factorial by decide).trans hn
  obtain ⟨x,hx⟩ : ∃ x : ℕ, 0 < x ∧ 372096000*x ≤ 2*n-3162816000 ∧
      2*n-3162816000 < 372096000*x+372096000 := by
    let z := 2*n-3162816000
    have q := Nat.mod_add_div z 372096000
    have t := Nat.mod_lt z (show 0 < 372096000 by decide)
    refine ⟨z/372096000,?_,?_,?_⟩ <;> omega
  by_cases d : 17 ∣ x
  · refine ⟨x+1,by omega,?_,?_⟩
    · omega
    · unfold Near
      omega
  · refine ⟨x,hx.1,d,?_⟩
    unfold Near
    omega

set_option maxHeartbeats 2800000 in
theorem starting_choice {r : ℕ} (hr : 0 < r) :
    ∃ J : ℕ → Fin 18, Maxima r J ∧ ∀ i : Fin 18,
      (initialBox i.val (bill ⟨J,small⟩ i)).holds (r+i.val).factorization := by
  obtain ⟨C,mc,pc⟩ := prefer r (deviation 17) (by decide : 0 < 18)
  obtain ⟨A,ma,pa⟩ := prefer r (against (C 2).val) (by decide : 0 < 18)
  let J (p : ℕ) := if (p=3 ∨ p=7) ∧ C 2 = C 5 then A p else C p
  have mx : Maxima r J := by
    intro p i
    dsimp only [J]
    split
    · exact ma p i
    · exact mc p i
  refine ⟨J,mx,?_⟩
  intro i p hp
  rw [← eqps] at hp
  have prime := Nat.prime_of_mem_primesBelow hp
  let b := bill ⟨J,small⟩ i
  have p2 : 2 ∈ b ↔ C 2 = i := by
    simp [b,bill,J,show 2 ∈ small by decide]
  have p5 : 5 ∈ b ↔ C 5 = i := by
    simp [b,bill,J,show 5 ∈ small by decide]
  by_cases eq : p = 17
  · subst p
    have no : 17 ∉ b := fun h => (show 17 ∉ small by decide) (mem_filter.mp h).1
    change (initialBox i.val b).lo 17 ≤ _ ∧ ((initialBox i.val b).hi 17 ≠ 0 → _)
    simp only [initialBox, if_neg no,if_true]
    refine ⟨Nat.zero_le _,?_⟩
    exact fun no => (no rfl).elim
  have smallp : p ∈ small := by
    have h := (Nat.mem_primesBelow.mp hp).1
    exact Nat.mem_primesBelow.mpr ⟨by omega,prime⟩
  have bp : p ∈ b ↔ J p = i := by
    change p ∈ small.filter (fun q => J q = i) ↔ _
    exact mem_filter.trans (and_iff_right smallp)
  have le : p^Nat.log p 18 ≤ 18 := Nat.pow_log_le_self p (by decide)
  by_cases h : p ∈ b
  · have e := bp.mp h
    have dv := gets_power hr prime mx le
    rw [e] at dv
    have lg := (prime.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp dv
    change (initialBox i.val b).lo p ≤ _ ∧ ((initialBox i.val b).hi p ≠ 0 → _)
    simp only [initialBox, if_neg eq,if_pos h]
    refine ⟨?_,fun h0 => (h0 rfl).elim⟩
    split
    next smarter =>
      apply (prime.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp
      rw [pow_succ,mul_comm]
      by_cases especial : (p=3 ∨ p=7) ∧ C 2 = C 5
      · have ei : A p = i := by simpa only [J,if_pos especial] using e
        have both : 2 ∈ b ∧ 5 ∈ b := by
          by_contra no
          have none : 2 ∉ b ∧ 5 ∉ b := by
            rw [p2,p5] at no ⊢
            rw [especial.2] at no ⊢
            exact ⟨fun e => no ⟨e,e⟩,fun e => no ⟨e,e⟩⟩
          simp only [bonus, if_pos especial.1, if_neg no,if_pos none] at smarter
          contradiction
        have own : C 2 = A p := (p2.mp both.1).trans ei.symm
        rw [own] at pa
        simp only [bonus, if_pos especial.1, if_pos both] at smarter
        rw [← ei] at smarter ⊢
        exact against_more hr prime ma pa le (of_decide_eq_true smarter)
      · have ei : C p = i := by simpa only [J,if_neg especial] using e
        have more : p^Nat.log p 18 < gap (2*i.val) 17 := by
          by_cases pp : p = 3 ∨ p = 7
          · have no : ¬(2 ∈ b ∧ 5 ∈ b) := fun h' => especial
              ⟨pp,(p2.mp h'.1).trans (p5.mp h'.2).symm⟩
            simp only [bonus,if_pos pp,if_neg no] at smarter
            split at smarter
            · contradiction
            exact of_decide_eq_true smarter
          · simp only [bonus,if_neg pp] at smarter
            exact of_decide_eq_true smarter
        rw [← ei] at more ⊢
        exact center_more hr prime mc pc le more
    · omega
  · change (initialBox i.val b).lo p ≤ _ ∧ ((initialBox i.val b).hi p ≠ 0 → _)
    simp only [initialBox,if_neg h,if_neg eq]
    change _ ∧ (_ → (r+i.val).factorization p < (if p ∈ b then 0 else Nat.log p (max i.val (17-i.val)) + 1))
    rw [if_neg h]
    have w := lower_unique hr prime mx i (mt bp.mpr h)
    have lt := Nat.lt_pow_succ_log_self prime.one_lt (max i.val (17-i.val))
    refine ⟨Nat.zero_le _,fun _ => ?_⟩
    by_contra! bad
    exact (not_le.mpr lt) ((Nat.pow_le_pow_right prime.pos bad).trans w)

def shifted (s : Bounds) (m d : ℕ) : Bounds :=
  ⟨fun p => s.lo p + d.factorization p - m.factorization p,
   fun p => if s.hi p = 0 then 0 else
      (s.hi p-1 + d.factorization p - m.factorization p)+1⟩

set_option maxHeartbeats 2800000 in
theorem hold_shift {s : Bounds} {x} (hx : s.holds x) (m d : ℕ) :
    (shifted s m d).holds (fun p => x p + d.factorization p - m.factorization p) := by
  intro p hp
  obtain ⟨l,h⟩ := hx p hp
  simp only [shifted]
  split <;> omega

def possible (s : Bounds) (j a p : ℕ) : Bool :=
  if a = j then decide (s.hi p = 0 ∨ Nat.log p 18 +
      (if p ^ Nat.log p 18 ≤ max j (17-j) then 1 else 0) < s.hi p)
  else decide (p^(s.lo p) ∣ gap a j ∧
    (s.hi p = 0 ∨ Nat.log p 18 < s.hi p ∨ ¬ p^(s.hi p) ∣ gap a j))

set_option maxHeartbeats 2800000 in
theorem possible_imp {s : Bounds} {x j a p} (hx : s.holds x)
    (hp : p ∈ ps) (ha : allowed 18 j a p (x p)) : possible s j a p = true := by
  obtain ⟨l,h⟩ := hx p hp
  unfold allowed at ha
  unfold possible
  by_cases e : a = j
  · rw [if_pos e] at ha ⊢
    apply decide_eq_true
    split <;> omega
  · rw [if_neg e] at ha ⊢
    apply decide_eq_true
    refine ⟨(Nat.pow_dvd_pow p l).trans ha.1,?_⟩
    by_cases z : s.hi p = 0
    · exact Or.inl z
    by_cases u : Nat.log p 18 < s.hi p
    · exact Or.inr (Or.inl u)
    exact Or.inr (Or.inr (fun dvd => ha.2 (by omega)
      ((Nat.pow_dvd_pow p (show x p + 1 ≤ s.hi p by omega)).trans dvd)))

def forced (s : Bounds) (j : ℕ) := ps.filter (fun p => max j (17-j) < p^(s.lo p))
def Selection18 : Prop :=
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

def Done18 (n : ℕ) : Prop :=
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
abbrev Fits (L U S T u v a c E : ℕ) : Prop :=
  T ≤ U+c ∧ L+c+E ≤ T ∧
  20*S+10*v+218*E+48*c+20*(a*c) ≤ 48*T+10*u+170*c ∧
  20*S+10*u+218*E+218*c ≤ 48*T+10*v+20*(a*c)

set_option maxHeartbeats 2800000 in
theorem residual {n r T S u v L U a c e E Z : ℕ}
    (near : Near 17 n r S T u v)
    (ok : Fits L U S T u v a c E)
    (cost : e ≤ E) (lower : a*c ≤ Z) (upper : Z ≤ a*c+17*e) :
    ∃ R B : ℕ, c+e+R=T ∧ T*r+Z+B=n ∧ L ≤ R ∧ R ≤ U ∧
      122*R ≤ 20*B ∧ 20*B ≤ 218*R := by
  obtain ⟨top,bot,hi,lo⟩ := ok
  unfold Near at near
  rw [show (2*r+17)*T = 2*(T*r)+17*T by ring] at near
  have h : T*r+Z ≤ n := by omega
  refine ⟨T-(c+e),n-(T*r+Z),?_,?_,?_,?_,?_,?_⟩ <;> omega

def New (J : Book) (a : Fin 18) (c : ℕ) (i : Fin 18) :=
  if i = a then c else paid J i

def Class (r : ℕ) (J : Book) (R B : ℕ) : Prop :=
  (own J).card ≤ 6 ∧ 122*R ≤ 20*B ∧ 20*B ≤ 218*R ∧
    ((¬17 ∣ r ∧ 144000006 ≤ R ∧ R ≤ 563000000) ∨
     (144000006 ≤ R ∧ R ≤ 563000000 ∧ 17 ∈ J.P))

set_option maxHeartbeats 2800000 in
theorem settle {n r T c : ℕ} {J : Book} {a : Fin 18}
    (hr : 0 < r) (mx : Maxima r J.site) (lim : T ≤ (17:ℕ).factorial)
    (pool : small ⊆ J.P) (ha : a ∈ own J)
    (pc : 0 < c) (bc : c ∣ cap 18 a.val) (cc : cost J a ∣ c)
    (attain : ∀ Z : ℕ, a.val*c ≤ Z →
      Z ≤ a.val*c+17*(∑ i ∈ (own J).erase a, cost J i) →
      ∃ R B : ℕ, c+(∑ i ∈ (own J).erase a, cost J i)+R = T ∧
        T*r+Z+B = n ∧ Class r J R B) : Done18 n := by
  let f := New J a c
  have ap : f a = c := if_pos rfl
  have off : ∀ i ∈ univ.erase a, f i = paid J i := fun i hi => if_neg (mem_erase.mp hi).1
  have sp : ∀ i, f i ≠ 0 ↔ i ∈ own J := by
    intro i
    by_cases h : i=a
    · rw [h,ap]
      exact iff_of_true pc.ne' ha
    · rw [off i (mem_erase.mpr ⟨h,mem_univ _⟩)]
      simp [paid,(costpos J i).ne']
  have ss : ∑ i, f i = c + ∑ i ∈ (own J).erase a, cost J i := by
    rw [← add_sum_erase _ _ (mem_univ a),ap,sum_congr rfl off]
    unfold paid
    rw [← sum_filter,show (univ.erase a).filter (fun i => i ∈ own J) = (own J).erase a by
      ext i; simp [and_comm]]
  let e := ∑ i ∈ (own J).erase a, cost J i
  have sum : ∑ i ∈ univ.erase a, f i = e := by
    rw [← add_sum_erase _ _ (mem_univ a),ap] at ss
    exact Nat.add_left_cancel ss
  have z : a.val*c ≤ ∑ i, i.val*f i ∧ (∑ i, i.val*f i) ≤ a.val*c+17*e := by
    rw [← add_sum_erase _ _ (mem_univ a),ap,←sum,Finset.mul_sum]
    refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left (sum_le_sum ?_) _⟩
    exact fun i _ => Nat.mul_le_mul_right _ (show i.val ≤ 17 by omega)

  obtain ⟨R,B,total,eq,good⟩ := attain _ z.1 z.2
  have fees (p : ℕ) (hp : p ∈ J.P) :
      f (J.site p) ≠ 0 ∧ p ^ (cap 18 (J.site p).val).factorization p ∣ f (J.site p) := by
    have mem : J.site p ∈ own J := mem_image_of_mem J.site hp
    refine ⟨(sp _).mpr mem,(charge_dvd J hp).trans ?_⟩
    by_cases h : J.site p = a
    · rw [h,ap]
      exact cc
    · rw [off _ (mem_erase.mpr ⟨h,mem_univ _⟩),paid,if_pos mem]
  refine ⟨r,hr,f,R,B,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases h : i = a
    · rw [h,ap]
      exact bc
    · have mem := (sp i).mp hi
      rw [off i (mem_erase.mpr ⟨h,mem_univ _⟩),paid,if_pos mem]
      exact Nat.gcd_dvd_left _ _
  · intro q hq lq
    have hh := fees q (pool (Nat.mem_primesBelow.mpr ⟨lq,hq⟩))
    exact ⟨J.site q,hh.1,mx q,hh.2⟩
  · rw [ss]
    exact total.le.trans lim
  · rw [ss,total]
    exact eq
  · have hh : univ.filter (fun i => f i ≠ 0) = own J := by
      ext i; simp only [mem_filter,mem_univ,true_and,sp]
    rw [hh]
    obtain ⟨ct,x,y,h⟩ := good
    refine ⟨ct,x,y,?_⟩
    rcases h with g|⟨l,u,hs⟩
    · exact Or.inl g
    · have f17 := fees 17 hs
      exact Or.inr ⟨l,u,J.site 17,f17.1,mx 17,f17.2⟩

def excess (i : ℕ) (b : Finset ℕ) :=
  min ((6-b.card)*price 18 i b) (key 18 small / key 18 b)

set_option maxHeartbeats 2800000 in
theorem direct {n r S : ℕ} {s : ℕ → Fin 18} {a : Fin 18}
    (hr : 0 < r) (safe : ¬17 ∣ r) (mx : Maxima r s)
    (near : Near 17 n r S S 0 0) (lim : S ≤ (17:ℕ).factorial)
    (ct : (own ⟨s,small⟩).card ≤ 6) (peak : Peak ⟨s,small⟩ a)
    (test : Fits 144000006 563000000 S S 0 0 a.val
      (cost ⟨s,small⟩ a) (excess a.val (bill ⟨s,small⟩ a))) : Done18 n := by
  let J : Book := ⟨s,small⟩
  have bound : (∑ i ∈ (own J).erase a, cost J i) ≤ excess a.val (bill J a) := by
    refine le_min ?_ (fee_limit peak.1 (Finset.Subset.refl _) sub)
    calc
      _ ≤ ∑ _i ∈ (own J).erase a, cost J a :=
        sum_le_sum fun i hi => peak.2 i (mem_erase.mp hi).2
      _ = ((own J).erase a).card * cost J a := by simp
      _ ≤ _ := by
        have count := bill_count a J
        rw [show J.P.card = 6 from six] at count
        exact Nat.mul_le_mul_right _ count
  apply settle (a:=a) (J:=J) hr mx lim (Finset.Subset.refl _) peak.1
    (costpos J a) (Nat.gcd_dvd_left _ _) (dvd_refl _)
  intro Z lo hi
  obtain ⟨R,B,hR,hB,l,u,x,y⟩ := residual near test bound lo hi
  exact ⟨R,B,hR,hB,ct,x,y,Or.inl ⟨safe,l,u⟩⟩

set_option maxHeartbeats 2800000 in
theorem moved {n r S T u v c : ℕ} {s : ℕ → Fin 18} {a : Fin 18} {Q : Finset ℕ}
    (hr : 0 < r) (mx : Maxima r s) (near : Near 17 n r S T u v)
    (lim : T ≤ (17:ℕ).factorial) (two : 2 ≤ Q.card) (incl : Q ⊆ bill ⟨s,large⟩ a)
    (pc : 0 < c) (bc : c ∣ cap 18 a.val) (cc : cost ⟨s,large⟩ a ∣ c)
    (ok : Fits 144000006 563000000 S T u v a.val c
      (key 18 large / key 18 Q)) : Done18 n := by
  let J : Book := ⟨s,large⟩
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  have ha : a ∈ own J := mem_image.mpr ⟨p,mem_filter.mp (incl hp)⟩
  have ct : (own J).card ≤ 6 := by
    have h : 2 ≤ (bill J a).card := two.trans (card_le_card incl)
    have count := bill_count a J
    rw [show J.P.card = 7 from seven] at count
    have := card_erase_add_one ha
    omega
  have bound : (∑ i ∈ (own J).erase a, cost J i) ≤ key 18 large / key 18 Q := by
    exact fee_limit ha incl (Finset.Subset.refl _)
  apply settle (J:=J) hr mx lim sub ha pc bc cc
  intro Z lo hi
  obtain ⟨R,B,hR,hB,l,u,x,y⟩ := residual near ok bound lo hi
  exact ⟨R,B,hR,hB,ct,x,y,Or.inr ⟨l,u,show 17 ∈ large by decide⟩⟩
def allowedAt (s : Bounds) (j : ℕ) := ps.filter (fun p => possible s j j p = true)

structure Row where
  m : ℕ
  d : ℕ
  j : ℕ
  c : ℕ

def inspect (S i : ℕ) (r : Row) (s : Bounds) : Bool :=
  let m := r.m
  let d := r.d
  let j := r.j
  let c := r.c
  let T := m*(S/d)
  let u := 2*j*T+17*S
  let v := 17*T+2*i*S
  let b := shifted s m d
  let Q := forced b j
  let E := key 18 large / key 18 Q
  decide (0 < m ∧ 0 < d ∧ j < 18 ∧ d ∣ S ∧
    m ∣ (∏ p ∈ ps, p ^ s.lo p) ∧
    T ≤ (17:ℕ).factorial ∧ 2*S + gap u v ≤ 17*T ∧
    2 ≤ Q.card ∧ 0 < c ∧ c ∣ cap 18 j ∧ price 18 j (allowedAt b j) ∣ c ∧
    Fits 144000006 563000000 S T u v j c E)

def atSite (S i : ℕ) (route : ℕ → Row) : Bool :=
  decide (∀ b ∈ small.powerset, b.Nonempty →
    Fits 144000006 563000000 S S 0 0 i (price 18 i b) (excess i b) ∨
    inspect S i (route (key 18 b)) (initialBox i b) = true)

set_option maxHeartbeats 2800000 in
theorem inspect_imp {r n S : ℕ} {i : Fin 18} {s : Bounds} (route : Row)
    (hn : (18:ℕ).factorial ≤ n) (pos : 0 < S) (hr : 0 < r)
    (cp : Near 17 n r S S 0 0) (hx : s.holds (r+i.val).factorization)
    (ok : inspect S i.val route s = true) : Done18 n := by
  rcases route with ⟨m,d,j,c⟩
  unfold inspect at ok
  obtain ⟨hm,hd,hj,dv,ml,tl,fit,two,pc,bc,fee,test⟩ := of_decide_eq_true ok
  let b := shifted s m d
  have my : m ∣ (r+i.val) :=
    ml.trans ((Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => Nat.pow_dvd_pow p (hx p hp).1)).trans
        (subprod _ (Nat.add_pos_left hr _)))
  obtain ⟨t,ht,eq,close⟩ := rational (K:=17) (by decide) hn cp pos hm hd dv my tl fit
  let j' : Fin 18 := ⟨j,hj⟩
  obtain ⟨J,mx,pick⟩ := prefer t (against j'.val) (by decide : 0 < 18)
  have boost := residue_update hd hm (Nat.add_pos_left hr _) (Nat.add_pos_left ht _) eq
  have hx' : b.holds (t+j).factorization := by
    intro p hp
    rw [← boost p]
    exact hold_shift hx m d p hp
  have qsub : forced b j ⊆ bill ⟨J,large⟩ j' := by
    intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    have mem : p ∈ large := by rwa [eqps]
    have prime := Nat.prime_of_mem_primesBelow mem
    refine mem_filter.mpr ⟨mem,?_⟩
    by_contra no
    exact (hf.trans_le (Nat.pow_le_pow_right prime.pos (hx' p hp).1)).not_ge
      (lower_unique ht prime mx j' no)
  have may : bill ⟨J,large⟩ j' ⊆ allowedAt b j := by
    intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    change p ∈ large at hp
    change J p = j' at e
    have mem : p ∈ ps := by rwa [← eqps]
    refine mem_filter.mpr ⟨mem,possible_imp hx' mem ?_⟩
    have key := allowed_ok ht mx j' pick (Nat.prime_of_mem_primesBelow hp)
    rw [e] at key
    exact key
  have cc : cost ⟨J,large⟩ j' ∣ c := by
    refine dvd_trans ?_ fee
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Finset.prod_dvd_prod_of_subset _ _ _ may))
  exact moved ht mx close tl two qsub pc bc cc test

set_option maxHeartbeats 2800000 in
theorem select (jobs : ℕ → ℕ → Row) (tab : ∀ i : ℕ, i < 18 → atSite 186048000 i (jobs i) = true) :
    Selection18 := by
  intro n hn
  let S := 186048000
  have lim : S ≤ (17:ℕ).factorial := by decide
  have pos : 0 < S := by decide
  obtain ⟨r,hr,safe,cp⟩ := shifted_start hn
  obtain ⟨s,mx,box⟩ := starting_choice hr
  let J : Book := ⟨s,small⟩
  have smallcard : (own J).card ≤ 6 := card_image_le.trans six.le
  obtain ⟨i,peak⟩ := get_peak J (show 2 ∈ small by decide)
  have yes := tab i.val i.isLt
  unfold atSite at yes
  have sb : bill J i ⊆ small := filter_subset ..
  rcases of_decide_eq_true yes (bill J i) (mem_powerset.mpr sb) (listed peak.1) with keep|move
  · exact direct hr safe mx cp lim smallcard peak keep
  · exact inspect_imp (i:=i) _ hn pos hr cp (box i) move
def job0 (b : ℕ) : Row :=
  if b ∈ ([23887872] : List ℕ) then ⟨2,1,2,74649600⟩ else
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,7,373248000⟩ else
  if b ∈ ([1170505728, 146313216000, 15216574464, 2609152000, 1902071808000] : List ℕ) then ⟨49,3,6,2612736000⟩ else
  if b ∈ ([200704000] : List ℕ) then ⟨7,2,6,96768000⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 229605376, 167382319104] : List ℕ) then ⟨11,3,7,146313216⟩ else
  if b ∈ ([45056000, 2207744000, 585728000, 28700672000] : List ℕ) then ⟨11,4,7,25088000⟩ else
  if b ∈ ([49116375] : List ℕ) then ⟨121,85,1,49116375⟩ else
  if b ∈ ([1609445376000] : List ℕ) then ⟨385,6,4,11496038400⟩ else
  if b ∈ ([310542336, 53248000] : List ℕ) then ⟨13,3,6,373248000⟩ else
  if b ∈ ([58046625] : List ℕ) then ⟨273,16,6,2612736000⟩ else
  if b ∈ ([638512875] : List ℕ) then ⟨121,15,1,1277025750⟩ else
  if b ∈ ([20922789888000] : List ℕ) then ⟨315,2,6,28740096000⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done0 : atSite 186048000 0 job0 = true := by decide +kernel

def job1 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,7,373248000⟩ else
  if b ∈ ([1170505728, 146313216000, 15216574464, 2609152000] : List ℕ) then ⟨49,3,6,2612736000⟩ else
  if b ∈ ([200704000] : List ℕ) then ⟨7,2,6,96768000⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 229605376, 167382319104] : List ℕ) then ⟨11,3,7,146313216⟩ else
  if b ∈ ([45056000, 2207744000, 585728000, 28700672000] : List ℕ) then ⟨11,4,7,25088000⟩ else
  if b ∈ ([49116375] : List ℕ) then ⟨121,85,1,49116375⟩ else
  if b ∈ ([1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,8,14631321600⟩ else
  if b ∈ ([310542336, 53248000] : List ℕ) then ⟨13,3,6,373248000⟩ else
  if b ∈ ([58046625] : List ℕ) then ⟨273,16,6,2612736000⟩ else
  if b ∈ ([638512875] : List ℕ) then ⟨121,15,1,1277025750⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done1 : atSite 186048000 1 job1 = true := by decide +kernel

def job2 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,7,373248000⟩ else
  if b ∈ ([1170505728, 15216574464, 2609152000] : List ℕ) then ⟨49,3,6,2612736000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,8,14631321600⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 167382319104] : List ℕ) then ⟨11,3,7,146313216⟩ else
  if b ∈ ([2207744000, 585728000, 28700672000] : List ℕ) then ⟨11,4,7,25088000⟩ else
  if b ∈ ([49116375, 58046625, 638512875] : List ℕ) then ⟨49,17,5,7016625⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨13,3,6,373248000⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done2 : atSite 186048000 2 job2 = true := by decide +kernel

def job3 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,7,373248000⟩ else
  if b ∈ ([1170505728, 15216574464, 2609152000] : List ℕ) then ⟨49,3,6,2612736000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,8,14631321600⟩ else
  if b ∈ ([12875563008, 3415965696, 167382319104] : List ℕ) then ⟨11,3,7,146313216⟩ else
  if b ∈ ([2207744000, 28700672000] : List ℕ) then ⟨11,4,7,25088000⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨13,3,6,373248000⟩ else
  if b ∈ ([638512875] : List ℕ) then ⟨49,17,5,7016625⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done3 : atSite 186048000 3 job3 = true := by decide +kernel

def job4 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,7,373248000⟩ else
  if b ∈ ([1170505728, 15216574464] : List ℕ) then ⟨49,3,6,2612736000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,8,14631321600⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 167382319104] : List ℕ) then ⟨11,3,7,146313216⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨13,3,6,373248000⟩ else
  if b ∈ ([28700672000] : List ℕ) then ⟨11,4,7,25088000⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done4 : atSite 186048000 4 job4 = true := by decide +kernel

def job5 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,7,373248000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,8,14631321600⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 167382319104] : List ℕ) then ⟨11,3,7,146313216⟩ else
  if b ∈ ([2207744000, 28700672000] : List ℕ) then ⟨11,4,7,25088000⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done5 : atSite 186048000 5 job5 = true := by decide +kernel

def job6 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,7,373248000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,8,14631321600⟩ else
  if b ∈ ([12875563008, 167382319104] : List ℕ) then ⟨11,3,7,146313216⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done6 : atSite 186048000 6 job6 = true := by decide +kernel

def job7 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,7,373248000⟩ else
  if b ∈ ([1170505728, 15216574464] : List ℕ) then ⟨7,3,7,146313216⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,8,14631321600⟩ else
  if b ∈ ([12875563008, 167382319104] : List ℕ) then ⟨11,3,7,146313216⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done7 : atSite 186048000 7 job7 = true := by decide +kernel

def job8 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,7,373248000⟩ else
  if b ∈ ([1170505728, 15216574464] : List ℕ) then ⟨7,3,7,146313216⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,8,14631321600⟩ else
  if b ∈ ([12875563008, 167382319104] : List ℕ) then ⟨11,3,7,146313216⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done8 : atSite 186048000 8 job8 = true := by decide +kernel

def job9 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,10,373248000⟩ else
  if b ∈ ([1170505728, 15216574464] : List ℕ) then ⟨7,3,10,146313216⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,9,14631321600⟩ else
  if b ∈ ([12875563008, 167382319104] : List ℕ) then ⟨11,3,10,146313216⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done9 : atSite 186048000 9 job9 = true := by decide +kernel

def job10 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,10,373248000⟩ else
  if b ∈ ([1170505728, 15216574464] : List ℕ) then ⟨7,3,10,146313216⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,9,14631321600⟩ else
  if b ∈ ([12875563008, 167382319104] : List ℕ) then ⟨11,3,10,146313216⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done10 : atSite 186048000 10 job10 = true := by decide +kernel

def job11 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,10,373248000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,9,14631321600⟩ else
  if b ∈ ([12875563008, 167382319104] : List ℕ) then ⟨11,3,10,146313216⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done11 : atSite 186048000 11 job11 = true := by decide +kernel

def job12 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,10,373248000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,9,14631321600⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 167382319104] : List ℕ) then ⟨11,3,10,146313216⟩ else
  if b ∈ ([2207744000, 28700672000] : List ℕ) then ⟨11,4,10,25088000⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done12 : atSite 186048000 12 job12 = true := by decide +kernel

def job13 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,10,373248000⟩ else
  if b ∈ ([1170505728, 15216574464] : List ℕ) then ⟨49,3,11,2612736000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,9,14631321600⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 167382319104] : List ℕ) then ⟨11,3,10,146313216⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨13,3,11,373248000⟩ else
  if b ∈ ([28700672000] : List ℕ) then ⟨11,4,10,25088000⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done13 : atSite 186048000 13 job13 = true := by decide +kernel

def job14 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,10,373248000⟩ else
  if b ∈ ([1170505728, 15216574464, 2609152000] : List ℕ) then ⟨49,3,11,2612736000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,9,14631321600⟩ else
  if b ∈ ([12875563008, 3415965696, 167382319104] : List ℕ) then ⟨11,3,10,146313216⟩ else
  if b ∈ ([2207744000, 28700672000] : List ℕ) then ⟨11,4,10,25088000⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨13,3,11,373248000⟩ else
  if b ∈ ([638512875] : List ℕ) then ⟨49,17,12,7016625⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done14 : atSite 186048000 14 job14 = true := by decide +kernel

def job15 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,10,373248000⟩ else
  if b ∈ ([1170505728, 15216574464, 2609152000] : List ℕ) then ⟨49,3,11,2612736000⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,9,14631321600⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 167382319104] : List ℕ) then ⟨11,3,10,146313216⟩ else
  if b ∈ ([2207744000, 585728000, 28700672000] : List ℕ) then ⟨11,4,10,25088000⟩ else
  if b ∈ ([49116375, 58046625, 638512875] : List ℕ) then ⟨49,17,12,7016625⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨13,3,11,373248000⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done15 : atSite 186048000 15 job15 = true := by decide +kernel

def job16 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,10,373248000⟩ else
  if b ∈ ([1170505728, 146313216000, 15216574464, 2609152000] : List ℕ) then ⟨49,3,11,2612736000⟩ else
  if b ∈ ([200704000] : List ℕ) then ⟨7,2,11,96768000⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 229605376, 167382319104] : List ℕ) then ⟨11,3,10,146313216⟩ else
  if b ∈ ([45056000, 2207744000, 585728000, 28700672000] : List ℕ) then ⟨11,4,10,25088000⟩ else
  if b ∈ ([49116375] : List ℕ) then ⟨121,85,16,49116375⟩ else
  if b ∈ ([1609445376000, 1902071808000, 20922789888000] : List ℕ) then ⟨245,3,9,14631321600⟩ else
  if b ∈ ([310542336, 53248000] : List ℕ) then ⟨13,3,11,373248000⟩ else
  if b ∈ ([58046625] : List ℕ) then ⟨273,16,11,2612736000⟩ else
  if b ∈ ([638512875] : List ℕ) then ⟨121,15,16,1277025750⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done16 : atSite 186048000 16 job16 = true := by decide +kernel

def job17 (b : ℕ) : Row :=
  if b ∈ ([23887872] : List ℕ) then ⟨2,1,15,74649600⟩ else
  if b ∈ ([2985984000, 32845824000, 38817792000, 426995712000] : List ℕ) then ⟨5,1,10,373248000⟩ else
  if b ∈ ([1170505728, 146313216000, 15216574464, 2609152000, 1902071808000] : List ℕ) then ⟨49,3,11,2612736000⟩ else
  if b ∈ ([200704000] : List ℕ) then ⟨7,2,11,96768000⟩ else
  if b ∈ ([262766592, 12875563008, 3415965696, 229605376, 167382319104] : List ℕ) then ⟨11,3,10,146313216⟩ else
  if b ∈ ([45056000, 2207744000, 585728000, 28700672000] : List ℕ) then ⟨11,4,10,25088000⟩ else
  if b ∈ ([49116375] : List ℕ) then ⟨121,85,16,49116375⟩ else
  if b ∈ ([1609445376000] : List ℕ) then ⟨385,6,13,11496038400⟩ else
  if b ∈ ([310542336, 53248000] : List ℕ) then ⟨13,3,11,373248000⟩ else
  if b ∈ ([58046625] : List ℕ) then ⟨273,16,11,2612736000⟩ else
  if b ∈ ([638512875] : List ℕ) then ⟨121,15,16,1277025750⟩ else
  if b ∈ ([20922789888000] : List ℕ) then ⟨315,2,11,28740096000⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done17 : atSite 186048000 17 job17 = true := by decide +kernel

def jobs (i : ℕ) : ℕ → Row :=
  if i = 0 then job0 else
  if i = 1 then job1 else
  if i = 2 then job2 else
  if i = 3 then job3 else
  if i = 4 then job4 else
  if i = 5 then job5 else
  if i = 6 then job6 else
  if i = 7 then job7 else
  if i = 8 then job8 else
  if i = 9 then job9 else
  if i = 10 then job10 else
  if i = 11 then job11 else
  if i = 12 then job12 else
  if i = 13 then job13 else
  if i = 14 then job14 else
  if i = 15 then job15 else
  if i = 16 then job16 else
  job17
set_option maxHeartbeats 2800000 in
theorem selected : Selection18 := by
  apply select jobs
  intro i hi
  interval_cases i
  · exact done0
  · exact done1
  · exact done2
  · exact done3
  · exact done4
  · exact done5
  · exact done6
  · exact done7
  · exact done8
  · exact done9
  · exact done10
  · exact done11
  · exact done12
  · exact done13
  · exact done14
  · exact done15
  · exact done16
  · exact done17
end Scale18

theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H2_R3.H1 := Scale18.selected
