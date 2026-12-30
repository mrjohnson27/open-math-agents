import OMAReductions.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

-- Scott Patterson with OpenAI Codex. Based on the CP016 owner selector
-- and the Sun project at 5cb1ddc. A single 17-term initial scale, with
-- arbitrary prime valuation cuts and one residual interval.
open Finset
namespace Scale
def cap (k i : ℕ) := i.factorial * (k-1-i).factorial
def key (k : ℕ) (b : Finset ℕ) := ∏ p ∈ b, p ^ ((k-1).factorial.factorization p)
def price (k i : ℕ) (b : Finset ℕ) := Nat.gcd (cap k i) (key k b)
def gap (a b : ℕ) := (a-b)+(b-a)

def extra (k i : ℕ) (b : Finset ℕ) (_P : ℕ) :=
  let w := 6-b.card
  let F := (k-1).factorial / key k b
  min (w * price k i b) F

def Initial (k i : ℕ) (b : Finset ℕ) (x : ℕ → ℕ) : Prop :=
  ∀ p ∈ k.primesBelow,
    (p ∈ b → Nat.log p k ≤ x p ∧ (p ^ Nat.log p k < gap (2*i) (k-1) → Nat.log p k < x p)) ∧
    (p ∉ b → p ^ x p ≤ max i (k-1-i))

def allowed (k j a p e : ℕ) : Prop :=
  if a = j then
    Nat.log p k ≤ e ∧ (p ^ Nat.log p k ≤ max j (k-1-j) → Nat.log p k < e)
  else p^e ∣ gap a j ∧ (e < Nat.log p k → ¬ p^(e+1) ∣ gap a j)

def maxcount (a j : ℕ) (b Q : Finset ℕ) : ℕ :=
  if a = j ∨ Q.card = 0 then 7-b.card else 8-b.card-Q.card

end Scale

open Finset
namespace Scale


variable {k : ℕ}
def own (J : ℕ → Fin k) := k.primesBelow.image J
def bill (J : ℕ → Fin k) (i : Fin k) := k.primesBelow.filter (fun p => J p = i)
def cost (J : ℕ → Fin k) (i : Fin k) := price k i.val (bill J i)
def paid (J : ℕ → Fin k) (i : Fin k) := if i ∈ own J then cost J i else 0
def full (J : ℕ → Fin k) (i : Fin k) := key k (bill J i)
def Peak (J : ℕ → Fin k) (i : Fin k) :=
  i ∈ own J ∧ ∀ j ∈ own J, cost J j ≤ cost J i

variable {J : ℕ → Fin k} {i j : Fin k}

set_option maxHeartbeats 2800000 in
theorem listed (hi : i ∈ own J) : (bill J i).Nonempty := by
  obtain ⟨p,hp,ep⟩ := mem_image.mp hi
  exact ⟨p,mem_filter.mpr ⟨hp,ep⟩⟩

set_option maxHeartbeats 2800000 in
theorem boxpos (k i : ℕ) : 0 < cap k i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

set_option maxHeartbeats 2800000 in
theorem costpos (J : ℕ → Fin k) (i : Fin k) : 0 < cost J i :=
  Nat.gcd_pos_of_pos_left _ (boxpos k i.val)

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
theorem charge_dvd (J : ℕ → Fin k) {p : ℕ} (hp : p ∈ k.primesBelow) :
    p ^ (cap k (J p).val).factorization p ∣ cost J (J p) := by
  have le : (cap k (J p).val).factorization p ≤ (k-1).factorial.factorization p :=
    (Nat.factorization_le_iff_dvd (boxpos k (J p).val).ne' (Nat.factorial_ne_zero _)).mpr
      (Nat.factorial_mul_factorial_dvd_factorial (show (J p).val ≤ k-1 by omega)) p
  exact Nat.dvd_gcd (Nat.ordProj_dvd _ _) ((pow_dvd_pow p le).trans
    (Finset.dvd_prod_of_mem _ (mem_filter.mpr ⟨hp,rfl⟩)))

set_option maxHeartbeats 2800000 in
theorem get_peak (J : ℕ → Fin k) (hk : 3 ≤ k) : ∃ i, Peak J i :=
  exists_max_image (own J) (cost J) ⟨J 2,mem_image_of_mem J
    (Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩)⟩

set_option maxHeartbeats 2800000 in
theorem key_mono {a b : Finset ℕ} {k i : ℕ} (h : a ⊆ b) :
    price k i a ≤ price k i b := by
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (boxpos _ _))
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  exact (Nat.gcd_dvd_right _ _).trans (Finset.prod_dvd_prod_of_subset _ _ _ h)

set_option maxHeartbeats 2800000 in
theorem bill_count (hs : k.primesBelow.card = 6) (i : Fin k) (J : ℕ → Fin k) :
    ((own J).erase i).card ≤ 6-(bill J i).card := by
  have sub : (own J).erase i ⊆ (k.primesBelow \ bill J i).image J := by
    intro a ha
    obtain ⟨ne,mem⟩ := mem_erase.mp ha
    obtain ⟨p,hp,rfl⟩ := mem_image.mp mem
    exact mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,fun h => ne (mem_filter.mp h).2⟩)
  have eq := card_sdiff_add_card_eq_card (filter_subset (fun p => J p = i) k.primesBelow)
  rw [hs] at eq
  exact (card_le_card sub).trans (card_image_le.trans (by unfold bill;omega))

set_option maxHeartbeats 2800000 in
theorem support_count (hs : k.primesBelow.card = 6) (hi : i ∈ own J) :
    (own J).card ≤ 7-(bill J i).card := by
  have m := bill_count hs i J
  have a := card_erase_add_one hi
  have b : (bill J i).card ≤ 6 := (card_le_card (filter_subset ..)).trans hs.le
  omega

set_option maxHeartbeats 2800000 in
theorem moved_count (hs : k.primesBelow.card = 6) (hi : i ∈ own J)
    (j : Fin k) {Q : Finset ℕ} (hq : Q ⊆ bill J j) :
    (own J).card ≤ maxcount i.val j.val (bill J i) Q := by
  unfold maxcount
  split
  · exact support_count hs hi
  next hn =>
    have ne : j ≠ i := fun h => hn (Or.inl (congrArg Fin.val h.symm))
    have hq' : Q.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (fun h => hn (Or.inr h)))
    obtain ⟨p,hp⟩ := hq'
    have hj : j ∈ (own J).erase i :=
      mem_erase.mpr ⟨ne,mem_image.mpr ⟨p,mem_filter.mp (hq hp)⟩⟩
    let s := k.primesBelow \ bill J i
    have qs : Q ⊆ s := by
      intro a ha
      obtain ⟨m,e⟩ := mem_filter.mp (hq ha)
      exact mem_sdiff.mpr ⟨m, fun hx => ne (e.symm.trans (mem_filter.mp hx).2)⟩
    have sub : ((own J).erase i).erase j ⊆ (s \ Q).image J := by
      intro a ha
      obtain ⟨d,h⟩ := mem_erase.mp ha
      obtain ⟨e,h⟩ := mem_erase.mp h
      obtain ⟨x,m,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨m,fun ht => e (mem_filter.mp ht).2⟩, fun ht => d (mem_filter.mp (hq ht)).2⟩)
    have aa := card_erase_add_one hi
    have ab := card_erase_add_one hj
    have ac := card_sdiff_add_card_eq_card qs
    have ad : s.card + (bill J i).card = 6 := (card_sdiff_add_card_eq_card
      (show bill J i ⊆ k.primesBelow from filter_subset ..)).trans hs
    have ae := (card_le_card sub).trans card_image_le
    omega

set_option maxHeartbeats 2800000 in
theorem all_full (J : ℕ → Fin k) : ∏ i ∈ own J, full J i ∣ (k-1).factorial := by
  have e := prod_fiberwise_of_maps_to
      (show ∀ p ∈ k.primesBelow, J p ∈ own J from fun p hp => mem_image_of_mem J hp)
      (fun p => p^((k-1).factorial.factorization p))
  exact e.dvd.trans (subprod _ (Nat.factorial_pos _))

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

set_option maxHeartbeats 2800000 in
theorem sharper {α : Type} (f : α → ℕ) (s : Finset α)
    (h : ∀ a ∈ s, 11 ≤ f a) (hs : 2 ≤ s.card) :
    ∑ a ∈ s, f a ≤ (∏ a ∈ s, f a) / 11 + 55 := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < s.card)
  have c := card_erase_add_one ha
  obtain ⟨b,hb⟩ := card_pos.mp (by omega : 0 < (s.erase a).card)
  have fs : ∀ x ∈ s.erase a, 11 ≤ f x := fun x hx => h _ (mem_erase.mp hx).2
  have ps : 11 ≤ ∏ x ∈ s.erase a, f x := (fs b hb).trans
    (Nat.le_of_dvd (Finset.prod_pos (fun x hx => by have := fs x hx;omega))
      (dvd_prod_of_mem f hb))
  have hsum := full_le f (s.erase a) fs
  have fa := h _ ha
  have q : 11*(f a+∏ x ∈ s.erase a, f x) ≤ f a*(∏ x ∈ s.erase a, f x)+121 := by nlinarith
  rw [← add_sum_erase _ _ ha,← mul_prod_erase _ _ ha]
  omega

set_option maxHeartbeats 2800000 in
theorem rest_bound (hs : k.primesBelow.card = 6)
    (hp : ∀ p ∈ k.primesBelow, 11 ≤ p ^ ((k-1).factorial.factorization p))
    (peak : Peak J i) :
    ∑ j ∈ (own J).erase i, cost J j ≤ extra k i.val (bill J i) (own J).card := by
  let s := (own J).erase i
  have ub : ∀ j ∈ s, 11 ≤ full J j := by
    intro j hj
    obtain ⟨p,hm⟩ := listed (mem_erase.mp hj).2
    exact (hp p (mem_filter.mp hm).1).trans (Nat.le_of_dvd (keypos _ _) (dvd_prod_of_mem _ hm))
  have sum : ∑ j ∈ s, cost J j ≤ ∑ j ∈ s, full J j :=
    sum_le_sum fun j _ => Nat.le_of_dvd (keypos _ _) (Nat.gcd_dvd_right _ _)
  have prod : ∏ j ∈ s, full J j ≤ (k-1).factorial / key k (bill J i) := by
    apply (Nat.le_div_iff_mul_le (keypos _ _)).mpr
    rw [mul_comm]
    exact (mul_prod_erase _ _ peak.1).le.trans (Nat.le_of_dvd (Nat.factorial_pos _) (all_full J))
  refine le_min ?_ ?_
  · calc
      _ ≤ ∑ _j ∈ s, cost J i := sum_le_sum fun j hj => peak.2 j (mem_erase.mp hj).2
      _ = s.card * cost J i := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (bill_count hs i J)
  · exact (sum.trans (full_le _ _ ub)).trans prod
end Scale

open Finset
namespace Scale


-- Adapted from SunSelection, SunPrefer and SunWindow in the Patterson development.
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
theorem initial_ok (hr : 0 < r) (mx : Maxima r J) (pick : Pref r (deviation (k-1)) J)
    (i : Fin k) : Initial k i.val (bill J i) ((r+i.val).factorization) := by
  intro q hq
  have hp := Nat.prime_of_mem_primesBelow hq
  have le : q^Nat.log q k ≤ k := Nat.pow_log_le_self q (by have := i.isLt;omega)
  have eq : q ∈ bill J i ↔ J q = i := by simp [bill,hq]
  rw [eq]
  constructor
  · intro e
    subst i
    refine ⟨(hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp
      (gets_power hr hp mx le), fun far => ?_⟩
    apply (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr _).ne').mp
    rw [pow_succ,mul_comm]
    exact center_more hr hp mx pick le far
  · exact lower_unique hr hp mx i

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
end Scale

open Finset
namespace Scale


def Near (K n r S T u v : ℕ) : Prop :=
  (2*r+K)*T + u ≤ 2*n + v + S ∧ 2*n + v ≤ (2*r+K)*T + u + S

-- Nearest-start argument adapted from SunRescale.
set_option maxHeartbeats 2800000 in
theorem begin_at {k n S : ℕ} (hk : 3 ≤ k) (hn : k.factorial ≤ n)
    (ps : 0 < S) (lim : S ≤ (k-1).factorial) :
    ∃ r : ℕ, 0 < r ∧ Near (k-1) n r S S 0 0 := by
  have h : k*(k-1).factorial = k.factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (Nat.factorial_succ (k-1)).symm
  have bound := (Nat.mul_le_mul_left k lim).trans (h.le.trans hn)
  let r := (2*n+S-(k-1)*S)/(2*S)
  have h2 : 0 < 2*S := by omega
  have hx : (k-1)*S + S = k*S := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have he := Nat.mod_add_div (2*n+S-(k-1)*S) (2*S)
  have ht := Nat.mod_lt (2*n+S-(k-1)*S) h2
  change _ + 2*S*r = _ at he
  have p : 0 < r := (Nat.le_div_iff_mul_le h2).mpr (by omega)
  rw [show 2*S*r = 2*r*S by ring] at he
  refine ⟨r,p,?_⟩
  unfold Near
  simp only [Nat.add_mul]
  constructor <;> omega

set_option maxHeartbeats 2800000 in
theorem rational {K n r S m d i j : ℕ} (hk : 16 ≤ K) (hn : (K+1).factorial ≤ n)
    (cp : Near K n r S S 0 0) (ps : 0 < S) (hm : 0 < m) (hd : 0 < d)
    (div : d ∣ S) (dv : m ∣ r+i)
    (bound : m*(S/d) ≤ K.factorial)
    (fit : S + gap (2*j*(m*(S/d)) + K*S) (K*(m*(S/d)) + 2*i*S) ≤ 16*(m*(S/d))) :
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
    have z : 2*j*T+K*S+S ≤ K*T+2*i*S+16*T := by
      unfold gap at fit
      change S + (2*j*T+K*S-(K*T+2*i*S)+(K*T+2*i*S-(2*j*T+K*S))) ≤ 16*T at fit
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
  change (2*t+K)*T + (2*j*T+K*S) ≤ 2*n + (K*T+2*i*S) + S ∧
    2*n + (K*T+2*i*S) ≤ (2*t+K)*T + (2*j*T+K*S) + S
  obtain ⟨u,v⟩ := cp
  omega

set_option maxHeartbeats 2800000 in
theorem residual {K n r T S u v L U g a c e E Z : ℕ}
    (ng : g ≤ K) (near : Near K n r S T u v)
    (top : T ≤ U+c) (bot : L+c+E ≤ T)
    (hi : S+v+(g+K)*E+(g+2*a)*c ≤ g*T+u+K*c)
    (lo : S+u+(g+K)*E+(g+K)*c ≤ g*T+v+2*a*c)
    (cost : e ≤ E) (lower : a*c ≤ Z) (upper : Z ≤ a*c+K*e) :
    ∃ R B : ℕ, c+e+R=T ∧ T*r+Z+B=n ∧ L ≤ R ∧ R ≤ U ∧ K*R ≤ 2*B+g*R ∧ 2*B ≤ K*R+g*R := by
  let R := T-(c+e)
  have eq : c+e+R=T := by unfold R;omega
  have ne := Nat.mul_le_mul_left (g+K) cost
  have gR := Nat.mul_le_mul_left g eq.le
  have gR' := Nat.mul_le_mul_left g eq.ge
  have kR := Nat.mul_le_mul_left K eq.le
  have kR' := Nat.mul_le_mul_left K eq.ge
  have y : K*R+2*(T*r+Z) ≤ 2*n+g*R := by
    nlinarith only [near.1,hi,ne,upper,gR',kR]
  have z : 2*n ≤ K*R+g*R+2*(T*r+Z) := by
    have ee := Nat.mul_le_mul_left K cost
    nlinarith only [near.2,lo,ne,lower,gR',kR']
  have p := Nat.mul_le_mul_right R ng
  refine ⟨R,n-(T*r+Z),eq,?_,?_,?_,?_,?_⟩ <;> omega

variable {k : ℕ} {J : ℕ → Fin k} {i : Fin k}

set_option maxHeartbeats 2800000 in
theorem charged_sum (h : i ∈ own J) :
    (∑ j, paid J j) = cost J i + ∑ j ∈ (own J).erase i, cost J j := by
  unfold paid
  rw [add_sum_erase _ _ h, ← Finset.sum_filter]
  simp

set_option maxHeartbeats 2800000 in
theorem charged_moment (h : i ∈ own J) :
    i.val * cost J i ≤ ∑ j, j.val * paid J j ∧
    (∑ j, j.val * paid J j) ≤ i.val*cost J i + (k-1)*(∑ j ∈ (own J).erase i, cost J j) := by
  have eq : (∑ j, j.val * paid J j) = ∑ j ∈ own J, j.val * cost J j := by
    simp only [paid,mul_ite,mul_zero]
    rw [← Finset.sum_filter]
    simp
  rw [eq,← add_sum_erase _ _ h, Finset.mul_sum]
  refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left (sum_le_sum ?_) _⟩
  intro j _
  exact Nat.mul_le_mul_right _ (show j.val ≤ k-1 by omega)

set_option maxHeartbeats 2800000 in
theorem support (J : ℕ → Fin k) : univ.filter (fun i => paid J i ≠ 0) = own J := by
  ext i
  simp [paid, (costpos J i).ne']
end Scale

open Finset
namespace Scale

def Selection17 : Prop :=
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

def Done17 (n : ℕ) : Prop :=
    (∃ r : ℕ, 0 < r ∧ ∃ (a : Fin 17 → ℕ) (R B : ℕ),
      (∀ i, a i ≠ 0 → a i ∣ i.val.factorial * (16-i.val).factorial) ∧
      (∀ p : ℕ, p.Prime → p < 17 → ∃ j : Fin 17, a j ≠ 0 ∧
        (∀ i : Fin 17, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (j.val.factorial * (16-j.val).factorial).factorization p ∣ a j) ∧
      (∑ i, a i) + R ≤ (16:ℕ).factorial ∧
      ((∑ i, a i) + R)*r + (∑ i, i.val * a i) + B = n ∧
      (univ.filter (fun i => a i ≠ 0)).card ≤ 5 ∧
      1500000 ≤ R ∧ R ≤ 179400000 ∧ 11*R ≤ 2*B ∧ 2*B ≤ 21*R)

def Limit17 (g L U h : ℕ) : Prop :=
  g = 5 ∧ L = 1500000 ∧ U = 179400000 ∧ h ≤ 5

def Pass17 (S T u v i : ℕ) (b : Finset ℕ) (h : ℕ) : Prop :=
  ∀ P : ℕ, P ≤ h → ∃ g L U : ℕ, Limit17 g L U P ∧
    let c := price 17 i b
    let E := extra 17 i b P
    T ≤ U+c ∧ L+c+E ≤ T ∧
    S + v + (g+16)*E + (g+2*i)*c ≤ g*T + u + 16*c ∧
    S + u + (g+16)*E + (g+16)*c ≤ g*T + v + 2*i*c

end Scale
open Finset
namespace Scale

set_option maxHeartbeats 2800000 in
theorem six17 : (17:ℕ).primesBelow.card = 6 := by decide +kernel

set_option maxHeartbeats 2800000 in
theorem full17 : ∀ p ∈ (17:ℕ).primesBelow, 11 ≤ p ^ ((16:ℕ).factorial.factorization p) :=
  by decide +kernel

set_option maxHeartbeats 2800000 in
theorem finish17 {n r S T u v : ℕ} {J : ℕ → Fin 17} {i : Fin 17}
    (hr : 0 < r) (mx : Maxima r J) (top : Peak J i)
    (near : Near 16 n r S T u v) (lim : T ≤ (16:ℕ).factorial)
    {h : ℕ} (count : (own J).card ≤ h)
    (pass : Pass17 S T u v i.val (bill J i) h) :
    Done17 n := by
  obtain ⟨g,L,U,b,h1,h2,h3,h4⟩ := pass (own J).card count
  have hg : g ≤ 16 := by unfold Limit17 at b;omega
  obtain ⟨R,B,total,eq,lo,hi,x,y⟩ := residual hg near h1 h2 h3 h4
    (rest_bound six17 full17 top) (charged_moment top.1).1 (charged_moment top.1).2
  refine ⟨r,hr,paid J,R,B,?_,?_,?_,?_,?_⟩
  · intro a ha
    unfold paid at ha ⊢
    split
    · exact Nat.gcd_dvd_left _ _
    next no => exact (ha (if_neg no)).elim
  · intro p hp lp
    have hh := Nat.mem_primesBelow.mpr ⟨lp,hp⟩
    have atp : paid J (J p) = cost J (J p) := if_pos (mem_image_of_mem J hh)
    refine ⟨J p,?_,mx p,?_⟩
    · rw [atp]
      exact (costpos J _).ne'
    · rw [atp]
      exact charge_dvd J hh
  · rw [charged_sum top.1]
    exact total.le.trans lim
  · rw [charged_sum top.1]
    change cost J i + _ + R = T at total
    rw [total]
    exact eq
  · rw [support]
    obtain ⟨rfl,rfl,rfl,p⟩ := b
    exact ⟨p,lo,hi,by omega,by omega⟩


def Fits (S T u v j c E : ℕ) : Prop :=
  T ≤ 179400000+c ∧ 1500000+c+E ≤ T ∧
  S+v+(5+16)*E+(5+2*j)*c ≤ 5*T+u+16*c ∧
  S+u+(5+16)*E+(5+16)*c ≤ 5*T+v+2*j*c

def New (J : ℕ → Fin 17) (a : Fin 17) (c : ℕ) (i : Fin 17) :=
  if i = a then c else paid J i

set_option maxHeartbeats 2800000 in
theorem anchor {n r S T u v c : ℕ} {J : ℕ → Fin 17} {a : Fin 17} {Q : Finset ℕ}
    (hr : 0 < r) (mx : Maxima r J) (near : Near 16 n r S T u v)
    (lim : T ≤ (16:ℕ).factorial) (two : 2 ≤ Q.card) (sub : Q ⊆ bill J a)
    (pc : 0 < c) (bc : c ∣ cap 17 a.val) (cc : cost J a ∣ c)
    (ok : Fits S T u v a.val c ((16:ℕ).factorial / key 17 Q)) : Done17 n := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < Q.card by omega)
  have ha : a ∈ own J := mem_image.mpr ⟨p,mem_filter.mp (sub hp)⟩
  have ct : (own J).card ≤ 5 := by
    have blade := support_count six17 ha
    have := card_le_card sub
    omega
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
  have z : a.val*c ≤ ∑ i, i.val*f i ∧ (∑ i, i.val*f i) ≤ a.val*c+16*e := by
    rw [← add_sum_erase _ _ (mem_univ a),ap,←sum,Finset.mul_sum]
    refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left (sum_le_sum ?_) _⟩
    exact fun i _ => Nat.mul_le_mul_right _ (show i.val ≤ 16 by omega)
  have bound : e ≤ (16:ℕ).factorial / key 17 Q := by
    let t := (own J).erase a
    have ub : ∀ j ∈ t, 11 ≤ full J j := by
      intro j hj
      obtain ⟨q,hm⟩ := listed (mem_erase.mp hj).2
      exact (full17 q (mem_filter.mp hm).1).trans (Nat.le_of_dvd (keypos _ _) (dvd_prod_of_mem _ hm))
    have su : e ≤ ∑ j ∈ t, full J j :=
      sum_le_sum fun j _ => Nat.le_of_dvd (keypos _ _) (Nat.gcd_dvd_right _ _)
    have le : key 17 Q ≤ full J a := Nat.le_of_dvd (keypos _ _) (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    apply (Nat.le_div_iff_mul_le (keypos _ _)).mpr
    rw [mul_comm]
    refine (Nat.mul_le_mul le (su.trans (full_le _ _ ub))).trans ?_
    exact (mul_prod_erase _ _ ha).le.trans (Nat.le_of_dvd (Nat.factorial_pos _) (all_full J))
  obtain ⟨R,B,total,eq,lo,hi,x,y⟩ := residual (g:=5) (by decide) near ok.1 ok.2.1 ok.2.2.1 ok.2.2.2 bound z.1 z.2
  refine ⟨r,hr,f,R,B,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases h : i = a
    · rw [h,ap]
      exact bc
    · have mem := (sp i).mp hi
      rw [off i (mem_erase.mpr ⟨h,mem_univ _⟩),paid,if_pos mem]
      exact Nat.gcd_dvd_left _ _
  · intro q hq lq
    have hh := Nat.mem_primesBelow.mpr ⟨lq,hq⟩
    have mem : J q ∈ own J := mem_image_of_mem J hh
    refine ⟨J q,(sp _).mpr mem,mx q,(charge_dvd J hh).trans ?_⟩
    by_cases h : J q = a
    · rw [h,ap]
      exact cc
    · rw [off _ (mem_erase.mpr ⟨h,mem_univ _⟩),paid,if_pos mem]
  · rw [ss]
    exact total.le.trans lim
  · rw [ss,total]
    exact eq
  · have hh : univ.filter (fun i => f i ≠ 0) = own J := by ext i; simp only [mem_filter,mem_univ,true_and,sp]
    rw [hh]
    exact ⟨ct,lo,hi,by omega,by omega⟩

end Scale
-- Scott Patterson with Codex. Compact local checking of transported valuations.
open Finset
namespace Scale

def ps : Finset ℕ := {2,3,5,7,11,13}
set_option maxHeartbeats 2800000 in
theorem eqps : (17:ℕ).primesBelow = ps := by decide +kernel

def good (S T u v i : ℕ) (b : Finset ℕ) (P g L U h : ℕ) : Bool :=
  let c := price 17 i b
  let E := extra 17 i b P
  decide (P ≤ h ∧ T ≤ U+c ∧ L+c+E ≤ T ∧
    S + v + (g+16)*E + (g+2*i)*c ≤ g*T + u + 16*c ∧
    S + u + (g+16)*E + (g+16)*c ≤ g*T + v + 2*i*c)

def band (S T u v i : ℕ) (b : Finset ℕ) (h : ℕ) : Bool :=
  good S T u v i b h 5 1500000 179400000 5

set_option maxHeartbeats 2800000 in
theorem band_imp {S T u v i b h} (ok : band S T u v i b h = true) :
    Pass17 S T u v i b h := by
  intro P hp
  unfold band good at ok
  obtain ⟨hh,inside⟩ := of_decide_eq_true ok
  exact ⟨5,1500000,179400000,⟨rfl,rfl,rfl,hp.trans hh⟩,inside⟩

structure Bounds where
  lo : ℕ → ℕ
  hi : ℕ → ℕ

def Bounds.holds (s : Bounds) (x : ℕ → ℕ) : Prop :=
  ∀ p ∈ ps, s.lo p ≤ x p ∧ (s.hi p ≠ 0 → x p < s.hi p)

def initialBox (i : ℕ) (b : Finset ℕ) : Bounds :=
  ⟨fun p => if p ∈ b then Nat.log p 17 + (if p^Nat.log p 17 < gap (2*i) 16 then 1 else 0) else 0,
   fun p => if p ∈ b then 0 else Nat.log p (max i (16-i)) + 1⟩

set_option maxHeartbeats 2800000 in
theorem hold_initial {i b x} (hx : Initial 17 i b x) : (initialBox i b).holds x := by
  intro p hp
  rw [← eqps] at hp
  have he := hx p hp
  have hh := (Nat.mem_primesBelow.mp hp).2
  by_cases e : p ∈ b
  · simp only [initialBox, if_pos e]
    have w := he.1 e
    change Nat.log p 17 ≤ x p ∧ (p ^ Nat.log p 17 < gap (2*i) 16 → Nat.log p 17 < x p) at w
    split <;> omega
  · simp only [initialBox, if_neg e]
    have w := he.2 e
    have lt := Nat.lt_pow_succ_log_self hh.one_lt (max i (16-i))
    refine ⟨Nat.zero_le _, fun _ => ?_⟩
    by_contra! bad
    exact (not_le.mpr lt) ((Nat.pow_le_pow_right hh.pos bad).trans w)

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
  if a = j then decide (s.hi p = 0 ∨ Nat.log p 17 +
      (if p ^ Nat.log p 17 ≤ max j (16-j) then 1 else 0) < s.hi p)
  else decide (p^(s.lo p) ∣ gap a j ∧
    (s.hi p = 0 ∨ Nat.log p 17 < s.hi p ∨ ¬ p^(s.hi p) ∣ gap a j))

set_option maxHeartbeats 2800000 in
theorem possible_imp {s : Bounds} {x j a p} (hx : s.holds x)
    (hp : p ∈ ps) (ha : allowed 17 j a p (x p)) : possible s j a p = true := by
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
    by_cases u : Nat.log p 17 < s.hi p
    · exact Or.inr (Or.inl u)
    exact Or.inr (Or.inr (fun dvd => ha.2 (by omega)
      ((Nat.pow_dvd_pow p (show x p + 1 ≤ s.hi p by omega)).trans dvd)))

def forced (s : Bounds) (j : ℕ) := ps.filter (fun p => max j (16-j) < p^(s.lo p))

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
  let u := 2*j*T+16*S
  let v := 16*T+2*i*S
  let b := shifted s m d
  let Q := forced b j
  let E := (16:ℕ).factorial / key 17 Q
  decide (0 < m ∧ 0 < d ∧ j < 17 ∧ d ∣ S ∧
    m ∣ (∏ p ∈ ps, p ^ s.lo p) ∧
    T ≤ (16:ℕ).factorial ∧ S + gap u v ≤ 16*T ∧
    2 ≤ Q.card ∧ 0 < c ∧ c ∣ cap 17 j ∧ price 17 j (allowedAt b j) ∣ c ∧
    T ≤ 179400000+c ∧ 1500000+c+E ≤ T ∧
    S+v+(5+16)*E+(5+2*j)*c ≤ 5*T+u+16*c ∧
    S+u+(5+16)*E+(5+16)*c ≤ 5*T+v+2*j*c)

def atSite (S i : ℕ) (route : ℕ → Row) : Bool :=
  decide (∀ b ∈ ps.powerset, b.Nonempty →
    band S S 0 0 i b (min 5 (7-b.card)) = true ∨
    inspect S i (route (key 17 b)) (initialBox i b) = true)

set_option maxHeartbeats 2800000 in
theorem inspect_imp {r n S : ℕ} {i : Fin 17} {s : Bounds} (route : Row)
    (hn : (17:ℕ).factorial ≤ n) (pos : 0 < S) (hr : 0 < r)
    (cp : Near 16 n r S S 0 0) (hx : s.holds (r+i.val).factorization)
    (ok : inspect S i.val route s = true) : Done17 n := by
  rcases route with ⟨m,d,j,c⟩
  unfold inspect at ok
  obtain ⟨hm,hd,hj,dv,ml,tl,fit,two,pc,bc,fee,h1,h2,h3,h4⟩ := of_decide_eq_true ok
  let b := shifted s m d
  have my : m ∣ (r+i.val) :=
    ml.trans ((Finset.prod_dvd_prod_of_dvd _ _ (fun p hp => Nat.pow_dvd_pow p (hx p hp).1)).trans
        (subprod _ (Nat.add_pos_left hr _)))
  obtain ⟨t,ht,eq,close⟩ := rational (K:=16) (by decide) hn cp pos hm hd dv my tl fit
  let j' : Fin 17 := ⟨j,hj⟩
  obtain ⟨J,mx,pick⟩ := prefer t (against j'.val) (by decide : 0 < 17)
  have boost := residue_update hd hm (Nat.add_pos_left hr _) (Nat.add_pos_left ht _) eq
  have hx' : b.holds (t+j).factorization := by
    intro p hp
    rw [← boost p]
    exact hold_shift hx m d p hp
  have qsub : forced b j ⊆ bill J j' := by
    intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    have mem := (eqps.symm ▸ hp : p ∈ (17:ℕ).primesBelow)
    have prime := Nat.prime_of_mem_primesBelow mem
    refine mem_filter.mpr ⟨mem,?_⟩
    by_contra no
    exact (hf.trans_le (Nat.pow_le_pow_right prime.pos (hx' p hp).1)).not_ge
      (lower_unique ht prime mx j' no)
  have may : bill J j' ⊆ allowedAt b j := by
    intro p hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    have mem : p ∈ ps := by rwa [← eqps]
    refine mem_filter.mpr ⟨mem,possible_imp hx' mem ?_⟩
    have key := allowed_ok ht mx j' pick (Nat.prime_of_mem_primesBelow hp)
    rw [e] at key
    exact key
  have cc : cost J j' ∣ c := by
    refine dvd_trans ?_ fee
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
      ((Nat.gcd_dvd_right _ _).trans (Finset.prod_dvd_prod_of_subset _ _ _ may))
  exact anchor ht mx close tl two qsub pc bc cc ⟨h1,h2,h3,h4⟩

set_option maxHeartbeats 2800000 in
theorem select (jobs : ℕ → ℕ → Row) (tab : ∀ i : ℕ, i < 17 → atSite 50319360 i (jobs i) = true) :
    Selection17 := by
  intro n hn
  let S := 50319360
  have lim : S ≤ (16:ℕ).factorial := by decide
  have pos : 0 < S := by decide
  obtain ⟨r,hr,cp⟩ := begin_at (k:=17) (by decide) hn pos lim
  obtain ⟨J,mx,pick⟩ := prefer r (deviation 16) (by decide : 0 < 17)
  by_cases more : (own J).card ≤ 5
  case neg =>
    have c : (own J).card ≤ 6 := card_image_le.trans six17.le
    exact Or.inl ⟨r,hr,J,mx,show (own J).card = 6 by omega,cp⟩
  right
  obtain ⟨i,peak⟩ := get_peak J (by decide)
  have yes := tab i.val i.isLt
  unfold atSite at yes
  have sub : bill J i ⊆ ps := by rw [← eqps]; exact filter_subset ..
  rcases of_decide_eq_true yes (bill J i) (mem_powerset.mpr sub) (listed peak.1) with keep|move
  · exact finish17 hr mx peak cp lim (le_min more (support_count six17 peak.1)) (band_imp keep)
  · exact inspect_imp (i:=i) _ hn pos hr cp (hold_initial (initial_ok hr mx pick i)) move
def job0 (b : ℕ) : Row :=
  if b ∈ ([23887872] : List ℕ) then ⟨1,1,1,1492992⟩ else
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,7,261273600⟩ else
  if b ∈ ([1170505728, 17661952] : List ℕ) then ⟨49,13,5,38320128⟩ else
  if b ∈ ([200704000, 2207744000, 2609152000] : List ℕ) then ⟨7,1,7,203212800⟩ else
  if b ∈ ([146313216000, 1609445376000] : List ℕ) then ⟨175,3,3,2874009600⟩ else
  if b ∈ ([262766592, 45056000, 13030875] : List ℕ) then ⟨11,3,7,37324800⟩ else
  if b ∈ ([12875563008, 15216574464] : List ℕ) then ⟨7,3,6,20901888⟩ else
  if b ∈ ([49116375] : List ℕ) then ⟨121,63,0,49116375⟩ else
  if b ∈ ([310542336, 53248000, 20873216, 58046625, 1902071808000] : List ℕ) then ⟨169,14,5,435456000⟩ else
  if b ∈ ([3415965696, 585728000, 426995712000, 229605376, 167382319104, 28700672000, 638512875, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done0 : atSite 50319360 0 job0 = true := by decide +kernel

def job1 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,7,261273600⟩ else
  if b ∈ ([1170505728, 12875563008, 15216574464] : List ℕ) then ⟨7,3,6,20901888⟩ else
  if b ∈ ([200704000, 2207744000, 2609152000] : List ℕ) then ⟨7,1,7,203212800⟩ else
  if b ∈ ([146313216000, 1609445376000] : List ℕ) then ⟨175,3,3,2874009600⟩ else
  if b ∈ ([262766592] : List ℕ) then ⟨11,3,7,37324800⟩ else
  if b ∈ ([49116375] : List ℕ) then ⟨121,63,0,49116375⟩ else
  if b ∈ ([310542336, 58046625, 1902071808000] : List ℕ) then ⟨169,14,5,435456000⟩ else
  if b ∈ ([3415965696, 585728000, 13030875, 426995712000, 229605376, 167382319104, 28700672000, 638512875, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done1 : atSite 50319360 1 job1 = true := by decide +kernel

def job2 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,7,261273600⟩ else
  if b ∈ ([1170505728, 12875563008, 15216574464] : List ℕ) then ⟨7,3,6,20901888⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([2207744000, 2609152000] : List ℕ) then ⟨7,1,7,203212800⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨3,1,8,1327104⟩ else
  if b ∈ ([3415965696, 585728000, 426995712000, 229605376, 167382319104, 28700672000, 638512875, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done2 : atSite 50319360 2 job2 = true := by decide +kernel

def job3 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,7,261273600⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([262766592] : List ℕ) then ⟨11,3,7,37324800⟩ else
  if b ∈ ([12875563008, 15216574464] : List ℕ) then ⟨7,3,6,20901888⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨3,1,8,1327104⟩ else
  if b ∈ ([3415965696, 426995712000, 167382319104, 28700672000, 638512875, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done3 : atSite 50319360 3 job3 = true := by decide +kernel

def job4 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,7,261273600⟩ else
  if b ∈ ([1170505728, 12875563008, 15216574464] : List ℕ) then ⟨7,3,6,20901888⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([262766592] : List ℕ) then ⟨11,3,7,37324800⟩ else
  if b ∈ ([2207744000] : List ℕ) then ⟨7,1,7,203212800⟩ else
  if b ∈ ([3415965696, 426995712000, 167382319104, 28700672000, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done4 : atSite 50319360 4 job4 = true := by decide +kernel

def job5 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,7,261273600⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([12875563008] : List ℕ) then ⟨7,3,6,20901888⟩ else
  if b ∈ ([2207744000] : List ℕ) then ⟨7,1,7,203212800⟩ else
  if b ∈ ([426995712000, 167382319104, 28700672000, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done5 : atSite 50319360 5 job5 = true := by decide +kernel

def job6 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 38817792000] : List ℕ) then ⟨5,2,8,33177600⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([32845824000] : List ℕ) then ⟨11,3,7,37324800⟩ else
  if b ∈ ([426995712000, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done6 : atSite 50319360 6 job6 = true := by decide +kernel

def job7 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 38817792000] : List ℕ) then ⟨5,2,8,33177600⟩ else
  if b ∈ ([1170505728, 12875563008, 15216574464] : List ℕ) then ⟨7,3,6,20901888⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([32845824000] : List ℕ) then ⟨11,3,7,37324800⟩ else
  if b ∈ ([426995712000, 167382319104, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done7 : atSite 50319360 7 job7 = true := by decide +kernel

def job8 (b : ℕ) : Row :=
  if b ∈ ([1170505728, 12875563008, 15216574464] : List ℕ) then ⟨7,3,6,20901888⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([167382319104, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done8 : atSite 50319360 8 job8 = true := by decide +kernel

def job9 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 38817792000] : List ℕ) then ⟨5,2,8,33177600⟩ else
  if b ∈ ([1170505728, 12875563008, 15216574464] : List ℕ) then ⟨7,3,10,20901888⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([32845824000] : List ℕ) then ⟨11,3,9,37324800⟩ else
  if b ∈ ([426995712000, 167382319104, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done9 : atSite 50319360 9 job9 = true := by decide +kernel

def job10 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 38817792000] : List ℕ) then ⟨5,2,8,33177600⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([32845824000] : List ℕ) then ⟨11,3,9,37324800⟩ else
  if b ∈ ([426995712000, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done10 : atSite 50319360 10 job10 = true := by decide +kernel

def job11 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,9,261273600⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([12875563008] : List ℕ) then ⟨7,3,10,20901888⟩ else
  if b ∈ ([2207744000] : List ℕ) then ⟨7,1,9,203212800⟩ else
  if b ∈ ([426995712000, 167382319104, 28700672000, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done11 : atSite 50319360 11 job11 = true := by decide +kernel

def job12 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,9,261273600⟩ else
  if b ∈ ([1170505728, 12875563008, 15216574464] : List ℕ) then ⟨7,3,10,20901888⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([262766592] : List ℕ) then ⟨11,3,9,37324800⟩ else
  if b ∈ ([2207744000] : List ℕ) then ⟨7,1,9,203212800⟩ else
  if b ∈ ([3415965696, 426995712000, 167382319104, 28700672000, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done12 : atSite 50319360 12 job12 = true := by decide +kernel

def job13 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,9,261273600⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([262766592] : List ℕ) then ⟨11,3,9,37324800⟩ else
  if b ∈ ([12875563008, 15216574464] : List ℕ) then ⟨7,3,10,20901888⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨3,1,8,1327104⟩ else
  if b ∈ ([3415965696, 426995712000, 167382319104, 28700672000, 638512875, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done13 : atSite 50319360 13 job13 = true := by decide +kernel

def job14 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,9,261273600⟩ else
  if b ∈ ([1170505728, 12875563008, 15216574464] : List ℕ) then ⟨7,3,10,20901888⟩ else
  if b ∈ ([146313216000, 1609445376000, 1902071808000] : List ℕ) then ⟨35,1,8,1625702400⟩ else
  if b ∈ ([2207744000, 2609152000] : List ℕ) then ⟨7,1,9,203212800⟩ else
  if b ∈ ([310542336] : List ℕ) then ⟨3,1,8,1327104⟩ else
  if b ∈ ([3415965696, 585728000, 426995712000, 229605376, 167382319104, 28700672000, 638512875, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done14 : atSite 50319360 14 job14 = true := by decide +kernel

def job15 (b : ℕ) : Row :=
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,9,261273600⟩ else
  if b ∈ ([1170505728, 12875563008, 15216574464] : List ℕ) then ⟨7,3,10,20901888⟩ else
  if b ∈ ([200704000, 2207744000, 2609152000] : List ℕ) then ⟨7,1,9,203212800⟩ else
  if b ∈ ([146313216000, 1609445376000] : List ℕ) then ⟨175,3,13,2874009600⟩ else
  if b ∈ ([262766592] : List ℕ) then ⟨11,3,9,37324800⟩ else
  if b ∈ ([49116375] : List ℕ) then ⟨121,63,16,49116375⟩ else
  if b ∈ ([310542336, 58046625, 1902071808000] : List ℕ) then ⟨169,14,11,435456000⟩ else
  if b ∈ ([3415965696, 585728000, 13030875, 426995712000, 229605376, 167382319104, 28700672000, 638512875, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done15 : atSite 50319360 15 job15 = true := by decide +kernel

def job16 (b : ℕ) : Row :=
  if b ∈ ([23887872] : List ℕ) then ⟨1,1,15,1492992⟩ else
  if b ∈ ([2985984000, 32845824000, 38817792000] : List ℕ) then ⟨25,3,9,261273600⟩ else
  if b ∈ ([1170505728, 17661952] : List ℕ) then ⟨49,13,11,38320128⟩ else
  if b ∈ ([200704000, 2207744000, 2609152000] : List ℕ) then ⟨7,1,9,203212800⟩ else
  if b ∈ ([146313216000, 1609445376000] : List ℕ) then ⟨175,3,13,2874009600⟩ else
  if b ∈ ([262766592, 45056000, 13030875] : List ℕ) then ⟨11,3,9,37324800⟩ else
  if b ∈ ([12875563008, 15216574464] : List ℕ) then ⟨7,3,10,20901888⟩ else
  if b ∈ ([49116375] : List ℕ) then ⟨121,63,16,49116375⟩ else
  if b ∈ ([310542336, 53248000, 20873216, 58046625, 1902071808000] : List ℕ) then ⟨169,14,11,435456000⟩ else
  if b ∈ ([3415965696, 585728000, 426995712000, 229605376, 167382319104, 28700672000, 638512875, 20922789888000] : List ℕ) then ⟨143,4,8,1625702400⟩ else
  ⟨0,0,0,0⟩
set_option maxHeartbeats 36000000 in
theorem done16 : atSite 50319360 16 job16 = true := by decide +kernel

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
  job16
set_option maxHeartbeats 2800000 in
theorem selected : Selection17 := by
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
end Scale

theorem OMA.solution : OMA.R_mo_507228_c2_R1_H1_R2_H2_R1_H3_R1_H1_R1_H1_R2.H1 := Scale.selected
