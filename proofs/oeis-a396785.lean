import OMAStatements.S_oeis_a396785

-- Problem: A396785. Infinitely many primes avoid the division steps of A381466.
-- Credit: @yxchen-leo
-- Source: https://oeis.org/A396785 (Sam Chapman), https://oeis.org/A381466
-- The statement was formalized by Sudharsan Rajendiran.
-- See also the earlier reduction by @stjordanis and notes by @survexman and
-- @perturbedmuffin on the local dynamics and rare large multipliers.
--
-- We select one reduced arithmetic progression, force any hit there to have a large
-- nearby multiplier, and give a summable upper bound for all such records. The final
-- comparison uses weights log(p)/p^s as s tends to one from above. The entire argument
-- works beyond any finite cutoff.

open OMA.S_oeis_a396785
open Finset

namespace Chap

section
-- The division index n has multiplier d n and output b n. The identity d n * b n = n applies
-- only at division steps.
def d (n : ℕ) := (b (n-1)).gcd n

theorem step {n : ℕ} (hn : 0 < n) :
    b n = if d n = 1 then b (n-1) + n else n / d n := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [b,d,Nat.succ_sub_one]

theorem div_n (n : ℕ) : d n ∣ n := Nat.gcd_dvd_right _ _

theorem div_prev (n : ℕ) : d n ∣ b (n-1) := Nat.gcd_dvd_left _ _

theorem d_pos {n : ℕ} (h : 0 < n) : 0 < d n :=
  Nat.pos_of_dvd_of_pos (div_n n) h

theorem added {n : ℕ} (hn : 0 < n) (hd : d n = 1) : b n = b (n-1) + n := by
  rw [step hn, if_pos hd]

theorem restored {n : ℕ} (hn : 0 < n) (hd : 1 < d n) : d n * b n = n := by
  rw [step hn, if_neg hd.ne']
  exact Nat.mul_div_cancel' (div_n n)

theorem b_pos (n : ℕ) : 0 < b n := by
  rcases eq_zero_or_pos n with h | h
  · rw [h,b]; decide
  rw [step h]
  split
  · omega
  exact Nat.div_pos (Nat.le_of_dvd h (div_n _)) (d_pos h)

theorem hit {p k : ℕ} (hp : 0 < p) (hk : 1 < k) (h : b (k*p) = p) :
    d (k*p) = k := by
  have hlt : p < k*p := by simpa using Nat.mul_lt_mul_of_pos_right hk hp
  have hh := d_pos (hp.trans hlt)
  by_cases hs : d (k*p) = 1
  · have := added (hp.trans hlt) hs
    omega
  have hr := restored (hp.trans hlt) (by omega)
  rw [h] at hr
  exact Nat.eq_of_mul_eq_mul_right hp hr

theorem next_add {m : ℕ} (hm : 0 < m) (hg : 1 < d m) : d (m+1) = 1 := by
  have hd := div_prev (m+1)
  simp only [Nat.add_sub_cancel] at hd
  have hn : d (m+1) ∣ m := hd.trans ⟨d m, by rw [mul_comm,restored hm hg]⟩
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hn).mp (div_n _))
end

section
-- There cannot be four consecutive additions. Between successive divisions the gaps and
-- triangular corrections are (2,1), (3,3), (4,6).
theorem odd_before {m : ℕ} (hm : m % 2 = 0) (h : d m = 1) :
    b (m-1) % 2 = 1 := by
  by_contra! hn
  have hd : 2 ∣ d m := Nat.dvd_gcd (by omega) (by omega)
  omega

theorem even_gap {m : ℕ} (h : 0 < m) (hm : m % 2 = 0) (h₁ : d m = 1)
    (h₂ : d (m+1) = 1) (h₃ : d (m+2) = 1) : False := by
  have ha := odd_before hm h₁
  have hb := odd_before (m := m+2) (by omega) h₃
  have hc := added h h₁
  have he := added (show 0 < m+1 by omega) h₂
  rw [Nat.add_sub_cancel] at he
  rw [show m+2-1 = m+1 by omega] at hb
  omega

theorem short_run {m : ℕ} (h : 0 < m)
    (h₁ : d m = 1) (h₂ : d (m+1) = 1) (h₃ : d (m+2) = 1) (h₄ : d (m+3) = 1) :
    False := by
  by_cases he : m%2 = 0
  · exact even_gap h he h₁ h₂ h₃
  exact even_gap (m := m+1) (by omega) (by omega) h₂ h₃ h₄

structure Link (m n j t : ℕ) : Prop where
  pos : 0 < m
  left : 1 < d m
  right : 1 < d n
  eqn : n = m + j
  kind : (j = 2 ∧ t = 1) ∨ (j = 3 ∧ t = 3) ∨ (j = 4 ∧ t = 6)
  balance : b (n-1) + t = b m + (j-1)*n

theorem prev_aux {m : ℕ} (hm : 0 < m) (hd : 1 < d (m+4)) :
    ∃ s j t, Link s (m+4) j t := by
  have he : d (m+3) = 1 := by
    have hp := d_pos (by omega : 0 < m+3)
    by_contra hn
    have ha := next_add (m := m+3) (by omega) (by omega)
    exact hd.ne' ha
  have h₃ := added (by omega : 0 < m+3) he
  rw [show m+3-1=m+2 by omega] at h₃
  have hr : m+4-1=m+3 := by omega
  have e₂ := d_pos (by omega : 0 < m+2)
  rcases eq_or_lt_of_le (show 1 ≤ _ from e₂) with h₂ | h₂
  · have ha := added (by omega : 0 < m+2) h₂.symm
    rw [show m+2-1=m+1 by omega] at ha
    have e₁ := d_pos (by omega : 0 < m+1)
    rcases eq_or_lt_of_le (show 1 ≤ _ from e₁) with h₁ | h₁
    · have hb := added (by omega : 0 < m+1) h₁.symm
      rw [Nat.add_sub_cancel] at hb
      have h₀ : 1 < d m := lt_of_le_of_ne (show 1 ≤ d m from d_pos hm)
        (fun h => short_run hm h.symm h₁.symm h₂.symm he)
      refine ⟨m,4,6,hm,h₀,hd,rfl,.inr (.inr ⟨rfl,rfl⟩),?_⟩
      rw [hr]
      omega
    refine ⟨m+1,3,3,by omega,h₁,hd,rfl,.inr (.inl ⟨rfl,rfl⟩),?_⟩
    rw [hr]
    omega
  refine ⟨m+2,2,1,by omega,h₂,hd,rfl,.inl ⟨rfl,rfl⟩,?_⟩
  rw [hr]
  omega

theorem prev {n : ℕ} (hn : 4 < n) (hd : 1 < d n) : ∃ m j t, Link m n j t := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m + 4 := ⟨n-4,by omega⟩
  exact prev_aux (by omega) hd
end

section
-- Local transfer and the elementary linear cutoff. The latter is also recorded in A396785.
variable {m n j t : ℕ}

theorem Link.caps (h : Link m n j t) : 2 ≤ j ∧ j ≤ 4 ∧ 1 ≤ t ∧ t ≤ 6 := by
  have := h.kind
  omega

theorem Link.congr (h : Link m n j t) : b m ≡ t [MOD d n] := by
  have u := (Nat.modEq_zero_iff_dvd.mpr (div_prev n)).add_right t
  have v := ((Nat.modEq_zero_iff_dvd.mpr (div_n n)).mul_left (j-1)).add_left (b m)
  rw [h.balance,zero_add] at u
  rw [mul_zero,add_zero] at v
  exact v.symm.trans u

theorem Link.divisor (h : Link m n j t) : d n ∣ t * d m + j := by
  have u := (h.congr.mul_right (d m)).add_right j
  rw [mul_comm (b m),restored h.pos h.left, ← h.eqn] at u
  exact (u.dvd_iff dvd_rfl).mp (div_n n)

theorem Link.bound (h : Link m n j t) : d n ≤ 6 * d m + 4 := by
  obtain ⟨hj,hj',ht,ht'⟩ := h.caps
  apply (Nat.le_of_dvd (by omega : 0 < t*d m+j) h.divisor).trans
  gcongr

theorem Link.output_one (h : Link m n j t) (he : b m = t) : b n = 1 := by
  have hr := h.balance
  rw [he,add_comm t] at hr
  have hd : n ∣ b (n-1) := ⟨j-1,by rw [mul_comm]; exact Nat.add_right_cancel hr⟩
  have hp : 0 < n := by have := h.pos; have := h.eqn; omega
  rw [step hp,if_neg h.right.ne',d,Nat.gcd_eq_right_iff_dvd.mpr hd,Nat.div_self hp]

theorem Link.jump (h : Link m n j t) (hp : 1 < b n) :
    d n ≤ b m + 6 := by
  have hu := h.caps
  by_contra! hf
  have he := h.congr.eq_of_lt_of_lt (by omega) (by omega)
  exact hp.ne' (h.output_one he)

theorem Link.left_lt (h : Link m n j t) (hp : 1 < b n) (hk : 6 < d n) :
    d m < b n := by
  have hs : d n ≤ b m := by
    by_contra! hf
    exact hp.ne' (h.output_one (h.congr.eq_of_lt_of_lt hf (h.caps.2.2.2.trans_lt hk)))
  have hmn : m < n := by have := h.eqn; have := h.caps; omega
  have he := restored (h.pos.trans hmn) h.right
  have hf : d n * d m < d n * b n := calc
    _ ≤ b m * d m := Nat.mul_le_mul_right _ hs
    _ = m := by rw [mul_comm,restored h.pos h.left]
    _ < _ := hmn.trans_eq he.symm
  exact Nat.lt_of_mul_lt_mul_left hf

theorem linear_bound (hn : 0 < n) (hp : 1 < b n) : d n + 2 ≤ 6 * b n := by
  by_cases h : 6 < d n
  · have hu := Nat.le_of_dvd hn (div_n n)
    obtain ⟨m,j,t,hl⟩ := prev (by omega) (by omega : 1 < d n)
    have := hl.bound
    have := hl.left_lt hp h
    omega
  omega
end

section
def advance (i x : ℕ) : ℕ :=
  if x.gcd i = 1 then x + i else i / x.gcd i
end

section
-- For three successive multipliers g,h,l, write u*g+i = h*a and b(m) = g*q+a. When a is small,
-- cancel g between successive transfers. This gives a positive multiple of l bounded by 264*q.
variable {s m n i j t u : ℕ}

theorem Link.rise (h : Link m n j t) : m < n := by
  have := h.eqn
  have := h.caps
  omega

theorem Link.big (h : Link m n j t) (hp : 1 < b n) (hd : 6 < d n) : d n ≤ b m := by
  by_contra! hf
  exact hp.ne' (h.output_one (h.congr.eq_of_lt_of_lt hf (h.caps.2.2.2.trans_lt hd)))

theorem Link.transfer (h : Link s m i u) (hp : 1 < b m) (hd : 6 < d m) :
    ∃ q a, 0 < q ∧ 0 < a ∧ b s = u + d m*q ∧ u*d s+i = d m*a ∧ b m = d s*q+a := by
  have hbs : u < b s := lt_of_le_of_lt h.caps.2.2.2 (hd.trans_le (h.big hp hd))
  obtain ⟨q,hq⟩ := (Nat.modEq_iff_dvd' hbs.le).mp h.congr.symm
  have hb : b s = u+d m*q := by omega
  obtain ⟨a,ha⟩ := h.divisor
  have hi := h.caps.1
  refine ⟨q,a,?_,?_,hb,ha,?_⟩
  · by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,mul_zero] at hq
    omega
  · by_contra! hf
    rw [Nat.eq_zero_of_le_zero hf,mul_zero] at ha
    omega
  apply Nat.eq_of_mul_eq_mul_left (show 0 < d m by omega)
  calc
    _ = m := restored (h.pos.trans h.rise) h.right
    _ = d s*(u+d m*q) + i := by rw [←hb,restored h.pos h.left,h.eqn]
    _ = d m*(d s*q+a) := by rw [mul_add (d m),←ha]; ring

theorem Link.cancel (h : Link m n j t) {g q a z : ℕ}
    (he : u*g+i = d m*a) (hm : b m = g*q+a) (hz : t = a+z) :
    d n ∣ (a*j+i*t)*q+u*t*z := by
  have hi : ((a*j+i*t)*q+u*t*z) + (u*t)*b m =
      (a*q)*(t*d m+j) + (u*t)*t := by
    calc
      _ = (a*j+(u*g+i)*t)*q+u*t*(a+z) := by rw [hm]; ring
      _ = _ := by rw [he,←hz]; ring
  have hd := (Nat.modEq_zero_iff_dvd.mpr h.divisor).mul_left (a*q)
  rw [mul_zero] at hd
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel (h.congr.mul_left (u*t))
  rw [hi]
  exact hd.add_right ((u*t)*t)

theorem Link.local_estimate (h : Link m n j t) (f : Link s m i u)
    {q a : ℕ} (hq : 0 < q) (ha : 0 < a)
    (he : u*d s+i = d m*a) (hm : b m = d s*q+a) (hs : a ≤ t) :
    d s*d m*d n ≤ 264*m := by
  obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hs
  have ht := h.caps
  have ht' := f.caps
  have h₁ : a*j+i*t ≤ 6*4+4*6 := by gcongr <;> omega
  have h₂ : u*t*z ≤ 6*6*6 := by gcongr <;> omega
  have hd : d n ≤ 264*q := calc
    _ ≤ (a*j+i*t)*q+u*t*z := Nat.le_of_dvd (by have : 0 < j := (by omega); positivity)
      (h.cancel he hm hz)
    _ ≤ 48*q+216 := Nat.add_le_add (Nat.mul_le_mul_right _ h₁) h₂
    _ ≤ _ := by omega
  calc
    _ ≤ d s*d m*(264*q) := Nat.mul_le_mul_left _ hd
    _ = 264*(d m*(d s*q)) := by ring
    _ ≤ 264*(d m*b m) := by rw [hm]; gcongr; omega
    _ = 264*m := by rw [restored h.pos h.left]
end

section
-- If a exceeds the next triangular correction, size cannot increase. Otherwise the preceding
-- cancellation bounds the product of three multipliers. Induction gives d(n)^3 <= 4000000*n
-- whenever the output is greater than one.
def size (m n t : ℕ) := min (t*d m) (6*d n)

theorem cube (n : ℕ) {m j t : ℕ} (h : Link m n j t) (hp : 1 < b n) :
    size m n t ^ 3 ≤ 500000*n := by
  induction n using Nat.strong_induction_on generalizing m j t with
  | h n ih =>
    have hl := h.rise
    have hv := h.caps
    have hx := Nat.mul_le_mul_right (d m) hv.2.2.2
    by_cases H : d m ≤ 6 ∨ d n ≤ 6
    · have hs : size m n t ≤ 36 := by unfold size; omega
      exact (Nat.pow_le_pow_left hs 3).trans (by omega)
    push Not at H
    obtain ⟨h₁,h₂⟩ := H
    have hb : 1 < b m := by have := h.big hp h₂; omega
    obtain ⟨s,i,u,f⟩ := prev (by have := Nat.le_of_dvd h.pos (div_n m); omega)
      (by omega : 1 < d m)
    obtain ⟨q,a,hq,ha,_,he,hm⟩ := f.transfer hb h₁
    rcases le_or_gt a t with hs | hs
    · have hz := h.local_estimate f hq ha he hm hs
      have hsm : size m n t ≤ 6*d m := by unfold size; omega
      have hsn : size m n t ≤ 6*d n := min_le_right _ _
      have hss : size m n t ≤ 48*d s := by have := f.bound; have := f.left; omega
      calc
        _ = size m n t*size m n t*size m n t := by ring
        _ ≤ (48*d s)*(6*d m)*(6*d n) := Nat.mul_le_mul (Nat.mul_le_mul hss hsm) hsn
        _ = 1728*(d s*d m*d n) := by ring
        _ ≤ _ := by omega
    have ht := Nat.mul_le_mul_left (d m) (show t+1 ≤ a from hs)
    rw [mul_add,mul_one,mul_comm (d m) t] at ht
    have hy : size m n t ≤ size s m u := by
      have := f.caps
      unfold size
      omega
    exact (Nat.pow_le_pow_left hy 3).trans ((ih m hl f hb).trans (by omega))

theorem cube_d {n : ℕ} (hn : 0 < n) (hp : 1 < b n) :
    d n ^ 3 ≤ 4000000*n := by
  by_cases he : d n < 8
  · exact (Nat.pow_le_pow_left (by omega : d n ≤ 7) 3).trans (by omega)
  obtain ⟨m,j,t,h⟩ := prev (by have := Nat.le_of_dvd hn (div_n n); omega)
    (by omega : 1 < d n)
  have hc := cube n h hp
  have hu := h.caps
  have hi := Nat.le_of_dvd (show 0 < t*d m+j by omega) h.divisor
  have h₂ : d n ≤ 2*size m n t := by unfold size; omega
  have h₃ := Nat.pow_le_pow_left h₂ 3
  rw [mul_pow] at h₃
  omega
end

section
-- Concentrate p at -2 on the odd part U of a large modulus and at -13 on its 2-part V. At a step
-- k*p-r with multiplier x, the parts shared with U and V divide 2*k+r and 13*k+r respectively.
structure Class (p U V : ℕ) : Prop where
  odd : U.Coprime 2
  pow : ∃ e : ℕ, V = 2^e
  left : U ∣ p+2
  right : V ∣ p+13

variable {p U V x y z k r : ℕ}

theorem Class.coprime (f : Class p U V) : U.Coprime V := by
  obtain ⟨e,he⟩ := f.pow
  rw [he]
  exact f.odd.pow_right _

theorem Class.split (f : Class p U V) (hx : x ∣ U*V) :
    x.gcd U * x.gcd V = x := by rw [←f.coprime.gcd_mul,Nat.gcd_eq_left hx]

theorem Class.low (f : Class p U V) (h : x ∣ y) (he : y+r = k*p) :
    x.gcd U ∣ 2*k+r := by
  have hd := (Nat.gcd_dvd_right x U).trans f.left
  have hy := (Nat.gcd_dvd_left x U).trans h
  apply (Nat.dvd_add_right hy).mp
  rw [show y + (2*k+r) = k*(p+2) by rw [mul_add,←he];ring]
  exact dvd_mul_of_dvd_right hd _

theorem Class.high (f : Class p U V) (h : x ∣ y) (he : y+r = k*p) :
    x.gcd V ∣ 13*k+r := by
  have hd := (Nat.gcd_dvd_right x V).trans f.right
  have hy := (Nat.gcd_dvd_left x V).trans h
  apply (Nat.dvd_add_right hy).mp
  rw [show y + (13*k+r) = k*(p+13) by rw [mul_add,←he];ring]
  exact dvd_mul_of_dvd_right hd _

theorem Class.two (f : Class p U V) (x : ℕ) : ∃ e : ℕ, x.gcd V = 2^e := by
  obtain ⟨e,he⟩ := f.pow
  obtain ⟨w,_,hw⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show x.gcd V ∣ 2^e by rw [←he]; exact Nat.gcd_dvd_right _ _)
  exact ⟨w,hw⟩

theorem Class.high_dvd (f : Class p U V) {e : ℕ} (he : 2^e ≤ x.gcd V) :
    2^e ∣ x := by
  obtain ⟨w,hw⟩ := f.two x
  rw [hw] at he
  have hl := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  exact (pow_dvd_pow 2 hl).trans (by rw [←hw]; exact Nat.gcd_dvd_left _ _)

def top (x : ℕ) : ℕ := x.gcd (2^64)
def cap (k r : ℕ) := (2*k+r)*top (13*k+r)

theorem cap_pos (hk : 0 < k) (r : ℕ) : 0 < cap k r :=
  Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_right _ (by decide))

theorem cap_bound (hk : 0 < k) (r : ℕ) : cap k r ≤ (2*k+r)*(13*k+r) :=
  Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _))

theorem Class.below64 (f : Class p U V) (hx : x.gcd V ≤ 2^64) : x.gcd V ∣ 2^64 := by
  obtain ⟨w,hw⟩ := f.two x
  rw [hw] at hx ⊢
  exact pow_dvd_pow _ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hx)

theorem Class.cap_dvd (f : Class p U V) (hx : x ∣ U*V) (hd : x ∣ y)
    (hy : y+r = k*p) (hk : 0 < k) (hr : 13*k+r ≤ 2^64) : x ∣ cap k r := by
  have h := f.high hd hy
  have h₂ := f.below64 ((Nat.le_of_dvd (by omega) h).trans hr)
  have hw := Nat.mul_dvd_mul (f.low hd hy) (Nat.dvd_gcd h h₂)
  rwa [f.split hx] at hw

theorem Class.top_eq (f : Class p U V) (hx : x ∣ U*V) (h0 : 0 < x)
    (hl : x ≤ 2^64) : top x = x.gcd V := by
  apply Nat.dvd_antisymm
  · have hd : top x ∣ x.gcd U*x.gcd V := by rw [f.split hx]; exact Nat.gcd_dvd_left _ _
    have hu := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_right x U) f.odd
    have hc : (top x).Coprime (x.gcd U) :=
      (Nat.Coprime.of_dvd_right (Nat.gcd_dvd_right x (2^64)) (hu.pow_right _)).symm
    exact hc.dvd_of_dvd_mul_left hd
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (f.below64
      ((Nat.le_of_dvd h0 (Nat.gcd_dvd_left _ _)).trans hl))
end

section
-- For small divisors the exact gcd can be tested without knowing p.
variable {p U V x y z k r : ℕ}

theorem gcd_flip (h : x ∣ y+z) : y.gcd x = z.gcd x := by
  apply Nat.dvd_antisymm
  · have hd := Nat.gcd_dvd_right y x
    exact Nat.dvd_gcd ((Nat.dvd_add_right (Nat.gcd_dvd_left y x)).mp (hd.trans h)) hd
  · have hd := Nat.gcd_dvd_right z x
    exact Nat.dvd_gcd ((Nat.dvd_add_left (Nat.gcd_dvd_left z x)).mp (hd.trans h)) hd

def virt (k r x : ℕ) : ℕ :=
  (2*k+r).gcd (x/top x) * (13*k+r).gcd (top x)

theorem Class.virtual (f : Class p U V) (hx : x ∣ U*V) (h0 : 0 < x)
    (hl : x ≤ 2^64) (hy : y+r = k*p) : y.gcd x = virt k r x := by
  have h : (x.gcd U).Coprime (x.gcd V) :=
    (f.coprime.of_dvd_left (Nat.gcd_dvd_right x U)).of_dvd_right (Nat.gcd_dvd_right x V)
  have e := h.gcd_mul y
  rw [f.split hx] at e
  have hw : x/top x = x.gcd U := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < top x from Nat.gcd_pos_of_pos_left _ h0)
    rw [Nat.div_mul_cancel (show top x ∣ x from Nat.gcd_dvd_left _ _),f.top_eq hx h0 hl,
        f.split hx]
  unfold virt
  rw [hw, f.top_eq hx h0 hl,e]
  congr 1
  · apply gcd_flip
    rw [show y+(2*k+r)=k*(p+2) by rw [mul_add,←hy];ring]
    exact dvd_mul_of_dvd_right ((Nat.gcd_dvd_right x U).trans f.left) _
  · apply gcd_flip
    rw [show y+(13*k+r)=k*(p+13) by rw [mul_add,←hy];ring]
    exact dvd_mul_of_dvd_right ((Nat.gcd_dvd_right x V).trans f.right) _
end

section
-- The gap between divisions is the first eligible gap. The earlier gcd tests must all be one.
variable {m n j t : ℕ}

theorem Link.last (h : Link m n j t) : d (n-1) = 1 := by
  have hp := h.pos
  have he := h.eqn
  have hk := h.caps
  have hn : 0 < n-1 := by omega
  have hd := d_pos hn
  by_contra hf
  have := next_add hn (by omega)
  rw [Nat.sub_add_cancel (by omega)] at this
  exact h.right.ne' this

theorem Link.second (h : Link m n j t) (hj : 2 < j) : d (m+2) = 1 := by
  have hp := h.pos
  have he := h.last
  rw [h.eqn] at he
  rcases h.kind with h1|h1|h1
  · omega
  · rwa [show m+j-1=m+2 by omega] at he
  rw [show m+j-1=m+3 by omega] at he
  have hh := added (by omega : 0 < m+3) he
  rw [show m+3-1=m+2 by omega] at hh
  have hb := h.balance
  rw [h.eqn,h1.1,h1.2,show m+4-1=m+3 by omega] at hb
  have hl := d_pos (by omega : 0 < m+2)
  by_contra hn
  have := restored (by omega : 0 < m+2) (by omega)
  have he' := Nat.mul_le_mul_right (b (m+2)) (show 1 ≤ d (m+2) from hl)
  omega

theorem Link.third (h : Link m n j t) (hj : 3 < j) : d (m+3) = 1 := by
  have hz := h.last
  have := h.eqn
  have := h.caps
  rwa [show n-1=m+3 by omega] at hz

theorem Link.b2 (h : Link m n j t) : b (m+2-1)+1 = b m + (2-1)*(m+2) := by
  have he := added (by omega : 0 < m+1) (next_add h.pos h.left)
  rw [Nat.add_sub_cancel] at he
  rw [show m+2-1=m+1 by omega]
  omega

theorem Link.b3 (h : Link m n j t) (hj : 2 < j) :
    b (m+3-1)+3 = b m + (3-1)*(m+3) := by
  have he := added (by omega : 0 < m+2) (h.second hj)
  have := h.b2
  rw [show m+3-1=m+2 by omega]
  omega
end

section
-- Removing the preceding denominator gives the exact test by one gcd, including for intermediate
-- addition steps.
variable {m n g p k y U V r j t : ℕ}

theorem stage (hm : 0 < m) (hg : 1 < d m) (he : m = y+t*d m)
    (hb : b (m+j-1)+t=b m+(j-1)*(m+j)) :
    d m*d (m+j) = y.gcd (d m*(t*d m+j)) := by
  have h₀ : d m*b (m+j-1) = y+(j-1)*(d m*(m+j)) := by
    apply Nat.add_right_cancel (m := d m*t)
    rw [←mul_add, hb, mul_add, restored hm hg]
    conv_lhs => lhs; rw [he]
    ring
  have h₁ : d m*(m+j)=d m*(t*d m+j)+y*d m := by
    conv_lhs => rhs; lhs; rw [he]
    ring
  unfold d at *
  rw [←Nat.gcd_mul_left,h₀,Nat.gcd_add_mul_right_left,h₁,Nat.gcd_add_mul_left_right]

def entry (k r g j t : ℕ) : ℕ :=
  virt k (r+t*g) (g*(t*g+j))

theorem Class.entry_eq (f : Class p U V) (hm : 0 < m) (hg : 1 < d m)
    (hx : d m*(t*d m+j) ∣ U*V) (ht : 0 < j) (hl : d m*(t*d m+j) ≤ 2^64)
    (he : t*d m ≤ m) (hr : m+r = k*p)
    (hb : b (m+j-1)+t=b m+(j-1)*(m+j)) :
    entry k r (d m) j t = d m*d (m+j) := by
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le he
  rw [add_comm] at hy
  rw [stage hm hg hy hb, f.virtual hx (by positivity) hl (show y+(r+t*d m)=k*p by omega)]
  rfl
end

section
structure Context (p U V B : ℕ) extends Class p U V where
  pos : 1 ≤ B
  size : 6*B+300 < p
  scope : ∀ a b : ℕ, 0 < a → 0 < b → a ≤ 10*B → b ≤ 10*B → a*b ∣ U*V

variable {p U V B m n k r g h j t : ℕ}

theorem Context.covers (f : Context p U V B) (hg : 1 < g) (hg' : g ≤ B) : g ∣ U*V := by
  simpa using f.scope g 1 (by omega) (by omega) (by omega) (by omega)

def rule (k r h g j t : ℕ) : Bool :=
  decide (entry k (r+j) g j t = g*h) &&
  (decide (j ≤ 2) || decide (entry k (r+j) g 2 1 = g)) &&
  (decide (j ≤ 3) || decide (entry k (r+j) g 3 3 = g))

theorem Context.test (f : Context p U V B) (e : Link m n j t)
    (hk : 1 < k) (hk' : k ≤ 100) (hr : n+r = k*p) (hr' : r ≤ 72) (hg : d m ≤ B) :
    d m ∣ cap k (r+j) ∧ rule k r (d n) (d m) j t = true := by
  have hp := f.size
  have hc := e.caps
  have hn := e.eqn
  have hm : m+(r+j) = k*p := by omega
  have h₀ := f.toClass.cap_dvd (f.covers e.left hg) (div_n m) hm (by omega) (by omega)
  have h₁ := (Nat.le_of_dvd (cap_pos (by omega : 0 < k) _) h₀).trans
    (cap_bound (by omega : 0 < k) _)
  have hu : d m ≤ 400000 := h₁.trans (calc
    _ ≤ 276*1376 := by gcongr <;> omega
    _ ≤ _ := by decide)
  have hm' := Nat.mul_le_mul_right p (show 1 ≤ k by omega)
  have h₂ : ∀ a u : ℕ, 0 < a → a ≤ 4 → u ≤ 6 →
      b (m+a-1)+u = b m+(a-1)*(m+a) →
      entry k (r+j) (d m) a u = d m*d (m+a) := by
    intro a u ha ha' h₃ hb
    have ht : u*d m ≤ 6*d m := Nat.mul_le_mul_right _ h₃
    have hl := e.left
    refine f.toClass.entry_eq e.pos hl (f.scope _ _ (by omega) (by omega) (by omega)
      (by omega)) ha ?_ (by omega) hm hb
    calc
      _ ≤ 400000*(6*400000+4) := by gcongr
      _ ≤ _ := by decide
  refine ⟨h₀,?_⟩
  simp only [rule,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [hn]
    exact h₂ j t (by omega) (by omega) (by omega) (hn ▸ e.balance)
  · by_cases h : j ≤ 2
    · exact .inl h
    right
    rw [h₂ 2 1 (by decide) (by decide) (by decide) e.b2, e.second (by omega),mul_one]
  · by_cases h : j ≤ 3
    · exact .inl h
    right
    rw [h₂ 3 3 (by decide) (by decide) (by decide) (e.b3 (by omega)), e.third (by omega),
      mul_one]
end

section
-- A kernel-evaluated search over divisor pairs. The first successful test may stop the search.
def probe (m : ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, i =>
    if m < i*i then false
    else (decide (m%i = 0) && (P i || P (m/i))) || probe m P n (i+1)

def anyDiv (m : ℕ) (P : ℕ → Bool) : Bool := probe m P m 1

theorem detect {m g i n : ℕ} {P : ℕ → Bool}
    (h : m%g = 0) (hu : g*g ≤ m) (h₁ : i ≤ g) (h₂ : g < i+n)
    (hp : P g = true ∨ P (m/g) = true) : probe m P n i = true := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have hi := (Nat.mul_le_mul h₁ h₁).trans hu
    rw [probe,if_neg hi.not_gt,Bool.or_eq_true]
    rcases eq_or_lt_of_le h₁ with rfl|h₀
    · left
      rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true]
      exact ⟨h,hp⟩
    exact .inr (ih (by omega) (by omega))

theorem anyDiv_of_dvd {m g : ℕ} {P : ℕ → Bool} (hm : 0 < m)
    (hd : g ∣ m) (h : P g = true) : anyDiv m P = true := by
  obtain ⟨z,he⟩ := hd
  have hg : g ∣ m := ⟨z,he⟩
  have hz : z ∣ m := ⟨g,by rw [mul_comm,←he]⟩
  have h₁ := Nat.le_of_dvd hm hg
  have h₂ := Nat.le_of_dvd hm hz
  have h₃ := Nat.pos_of_dvd_of_pos hg hm
  have h₄ := Nat.pos_of_dvd_of_pos hz hm
  rcases le_total g z with h₅|h₅
  · exact detect (Nat.mod_eq_zero_of_dvd hg) ((Nat.mul_le_mul_left g h₅).trans_eq
      he.symm) h₃ (by omega) (.inl h)
  refine detect (Nat.mod_eq_zero_of_dvd hz) ((Nat.mul_le_mul_right z h₅).trans_eq
    he.symm) h₄ (by omega) (.inr ?_)
  rwa [he,mul_comm,Nat.mul_div_cancel_left _ h₄]

def multiple (a y : ℕ) := decide (100*a < y) && decide (y%a = 0)

def wide (a : ℕ) : Bool :=
  decide (100*a < 6*cap 1 a + 4) &&
    anyDiv (cap 1 a) fun g =>
      multiple a (g+2) || multiple a (3*g+3) || multiple a (6*g+4)
end

section
-- The first two bounded predecessors force k <= 100. If the first multiplier has large 2-part
-- the second has small 2-part, giving a <= 300. The short arithmetic check below rules out the
-- remaining large k.
variable {p U V B k a m n i j t : ℕ}

theorem Class.two_gap (f : Class p U V) {x y : ℕ} (hd : x ∣ m) (he : y ∣ n)
    (hmn : n = m+i) (hi : 0 < i) : x.gcd V ≤ i ∨ y.gcd V ≤ i := by
  have hx : x.gcd V ∣ m := (Nat.gcd_dvd_left _ _).trans hd
  have hy : y.gcd V ∣ m+i := hmn ▸ ((Nat.gcd_dvd_left _ _).trans he : y.gcd V ∣ n)
  obtain ⟨u,hu⟩ := f.two x
  obtain ⟨v,hv⟩ := f.two y
  rcases le_total u v with h|h
  · have hxy : x.gcd V ∣ y.gcd V := by rw [hu,hv]; exact pow_dvd_pow _ h
    exact .inl (Nat.le_of_dvd hi ((Nat.dvd_add_right hx).mp (hxy.trans hy)))
  have hyx : y.gcd V ∣ x.gcd V := by rw [hu,hv]; exact pow_dvd_pow _ h
  exact .inr (Nat.le_of_dvd hi ((Nat.dvd_add_right (hyx.trans hx)).mp hy))

theorem no_wide : (List.range 300).all (fun i => !(wide (i+1))) = true := by
  decide +kernel

theorem no_wide_factor (ha : 0 < a) (ha' : a ≤ 300)
    (hd : d m ∣ cap 1 a)
    (hc : (j = 2 ∧ t = 1) ∨ (j = 3 ∧ t = 3) ∨ (j = 4 ∧ t = 6))
    (hk : 100 < k) (he : t*d m+j=k*a) : False := by
  have hn := List.all_eq_true.mp no_wide (a-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ha,Bool.not_eq_true'] at hn
  have hy : 100*a < t*d m+j := he ▸ Nat.mul_lt_mul_of_pos_right hk ha
  have ht : t*d m ≤ 6*d m := Nat.mul_le_mul_right _ (by omega)
  have hg := Nat.le_of_dvd (cap_pos (by decide : 0<1) a) hd
  apply Bool.false_ne_true (hn.symm.trans ?_)
  rw [wide,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,anyDiv_of_dvd (cap_pos (by decide) _) hd ?_⟩
  have h : multiple a (t*d m+j) = true := by
    rw [multiple,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨hy, Nat.mod_eq_zero_of_dvd ⟨k,by rw [he,mul_comm k a]⟩⟩
  rw [Bool.or_eq_true,Bool.or_eq_true]
  rcases hc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [one_mul] at h
    exact .inl (.inl h)
  · exact .inl (.inr h)
  exact .inr h

theorem Context.small {s u : ℕ} (f : Context p U V B) (h : Link m n j t)
    (e : Link s m i u) (hg : d m ≤ B) (hz : d s ≤ B)
    (hn : n=k*p) (hp : b n = p) (hk : 1 < k) : k ≤ 100 := by
  by_contra! hw
  have hs := f.size
  have hd : d n = k := by rw [hn] at hp ⊢; exact hit (by omega) hk hp
  have he := h.eqn
  have hf := e.eqn
  have hj := h.caps
  have hi := e.caps
  obtain ⟨q,a,_,ha,_,heq,hp'⟩ := h.transfer (by omega) (by omega)
  rw [hd] at heq
  rw [hp] at hp'
  have h₁ := f.covers h.left hg
  have h₂ := f.covers e.left hz
  have ht : t*d m ≤ 6*d m := Nat.mul_le_mul_right _ hj.2.2.2
  have hy : 100*a < k*a := Nat.mul_lt_mul_of_pos_right hw ha
  have hm : d m*q+a = 1*p := by omega
  have hu : a ≤ 300 := by
    rcases f.toClass.two_gap (div_n s) (div_n m) e.eqn (by omega) with h₃|h₃
    · have he' : s+(j+i)=k*p := by omega
      have hl := Nat.le_of_dvd (by omega : 0 < 2*k+(j+i)) (f.toClass.low (div_n s) he')
      have hz' := Nat.mul_le_mul hl (show (d s).gcd V ≤ 4 by omega)
      rw [f.toClass.split h₂] at hz'
      have := e.bound
      by_contra! hw'
      have := Nat.mul_le_mul_left k (show 301 ≤ a from hw')
      omega
    have hl := Nat.le_of_dvd (by omega : 0 < 2*1+a) (f.toClass.low (dvd_mul_right _ _) hm)
    have hg' := Nat.mul_le_mul hl (show (d m).gcd V ≤ 4 by omega)
    rw [f.toClass.split h₁] at hg'
    omega
  exact no_wide_factor ha hu (f.toClass.cap_dvd h₁ (dvd_mul_right _ _) hm
    (by decide) (by omega)) h.kind hw heq
end

section
-- Search backward from d(k*p)=k for eighteen division steps. All allowed predecessors must be
-- included.
def branch (k r h : ℕ) (next : ℕ → ℕ → Bool) (j t : ℕ) : Bool :=
  anyDiv (cap k (r+j)) fun g =>
    decide (1 < g) && rule k r h g j t && next (r+j) g

def possible (k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | a+1, r, h =>
    branch k r h (possible k a) 2 1 ||
    branch k r h (possible k a) 3 3 ||
    branch k r h (possible k a) 4 6

theorem can_enter {a r m n j k t : ℕ} (e : Link m n j t) (hk : 1 < k)
    (he : d m ∣ cap k (r+j)) (hv : rule k r (d n) (d m) j t = true)
    (h : possible k a (r+j) (d m) = true) : possible k (a+1) r (d n) = true := by
  have hb : branch k r (d n) (possible k a) j t = true := by
    refine anyDiv_of_dvd (cap_pos (by omega) _) he ?_
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨e.left,hv⟩,h⟩
  rw [possible,Bool.or_eq_true,Bool.or_eq_true]
  rcases e.kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (.inl hb)
  · exact .inl (.inr hb)
  exact .inr hb
end

section
-- To keep reductions small the certificate supplies a list of children. The kernel checks that
-- no possible child lies outside that list and recursively rules out every listed child.
def excluded (L : List (ℕ × ℕ)) (r g : ℕ) := !(L.contains (r,g))

def uncovered (k r h : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  branch k r h (excluded L) 2 1 || branch k r h (excluded L) 3 3 ||
  branch k r h (excluded L) 4 6

def closes (k a : ℕ) : List (ℕ × ℕ) → Prop
  | [] => True
  | (r,g)::L => possible k a r g = false ∧ closes k a L

theorem not_listed {k a r g : ℕ} {L : List (ℕ × ℕ)}
    (hL : closes k a L) (hp : possible k a r g = true) :
    excluded L r g = true := by
  have hl : (r,g) ∉ L := by
    induction L with
    | nil => simp
    | cons x l ih =>
      rcases x with ⟨b,c⟩
      rw [closes] at hL
      rw [List.mem_cons]
      rintro (h|h)
      · cases h
        exact Bool.false_ne_true (hL.1.symm.trans hp)
      exact ih hL.2 h
  simp [excluded,hl]

theorem probe_mono {P Q : ℕ → Bool} {m i n : ℕ}
    (h : ∀ g, P g = true → Q g = true)
    (hp : probe m P n i = true) : probe m Q n i = true := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rw [probe] at hp ⊢
    split
    · split at hp <;> simp_all
    rename_i hn
    rw [if_neg hn] at hp
    simp only [Bool.or_eq_true,Bool.and_eq_true] at hp ⊢
    exact hp.imp (fun p => ⟨p.1,p.2.imp (h _) (h _)⟩) (ih)

theorem prune {k a r h : ℕ} (L : List (ℕ × ℕ)) (he : uncovered k r h L = false)
    (hc : closes k a L) : possible k (a+1) r h = false := by
  have hm (j t : ℕ) (h₀ : branch k r h (possible k a) j t = true) :
      branch k r h (excluded L) j t = true := by
    unfold branch anyDiv at *
    refine probe_mono ?_ h₀
    intro g
    simp only [Bool.and_eq_true]
    exact fun hh => ⟨hh.1,not_listed hc hh.2⟩
  apply Bool.eq_false_iff.mpr
  intro h₀
  apply Bool.false_ne_true (he.symm.trans ?_)
  rw [possible,Bool.or_eq_true,Bool.or_eq_true] at h₀
  rw [uncovered,Bool.or_eq_true,Bool.or_eq_true]
  exact h₀.imp (Or.imp (hm _ _) (hm _ _)) (hm _ _)
end

section
-- The deepest search is for k = 9. The four indices of each pruned lemma are k, remaining depth,
-- offset and multiplier.
theorem pruned_9_3_39_6 : possible 9 3 39 6 = false :=
  by decide +kernel

theorem pruned_9_3_37_22 : possible 9 3 37 22 = false :=
  by decide +kernel

theorem pruned_9_4_37_55 : possible 9 4 37 55 = false :=
  by decide +kernel

theorem pruned_9_4_37_11 : possible 9 4 37 11 = false :=
  by decide +kernel

theorem pruned_9_4_36_27 : possible 9 4 36 27 = false :=
  by decide +kernel

theorem pruned_9_4_35_8 : possible 9 4 35 8 = false :=
  prune [(37,22),(39,6)] (by decide +kernel)
    ⟨pruned_9_3_37_22,pruned_9_3_39_6,trivial⟩

theorem pruned_9_5_35_212 : possible 9 5 35 212 = false :=
  by decide +kernel

theorem pruned_9_5_33_34 : possible 9 5 33 34 = false :=
  by decide +kernel

theorem pruned_9_5_33_2 : possible 9 5 33 2 = false :=
  prune [(35,8),(36,27),(37,11),(37,55)] (by decide +kernel)
    ⟨pruned_9_4_35_8,pruned_9_4_36_27,pruned_9_4_37_11,pruned_9_4_37_55,trivial⟩

theorem pruned_9_6_33_51 : possible 9 6 33 51 = false :=
  by decide +kernel

theorem pruned_9_6_33_3 : possible 9 6 33 3 = false :=
  by decide +kernel

theorem pruned_9_6_32_5 : possible 9 6 32 5 = false :=
  by decide +kernel

theorem pruned_9_6_31_196 : possible 9 6 31 196 = false :=
  by decide +kernel

theorem pruned_9_6_31_28 : possible 9 6 31 28 = false :=
  by decide +kernel

theorem pruned_9_6_31_4 : possible 9 6 31 4 = false :=
  prune [(33,2),(33,34),(35,212)] (by decide +kernel)
    ⟨pruned_9_5_33_2,pruned_9_5_33_34,pruned_9_5_35_212,trivial⟩

theorem pruned_9_7_31_49 : possible 9 7 31 49 = false :=
  by decide +kernel

theorem pruned_9_7_31_7 : possible 9 7 31 7 = false :=
  by decide +kernel

theorem pruned_9_7_29_2 : possible 9 7 29 2 = false :=
  prune [(31,4),(31,28),(31,196),(32,5),(33,3),(33,51)] (by decide +kernel)
    ⟨pruned_9_6_31_4,pruned_9_6_31_28,pruned_9_6_31_196,pruned_9_6_32_5,pruned_9_6_33_3,pruned_9_6_33_51,trivial⟩

theorem pruned_9_8_27_120 : possible 9 8 27 120 = false :=
  by decide +kernel

theorem pruned_9_8_27_60 : possible 9 8 27 60 = false :=
  by decide +kernel

theorem pruned_9_8_27_40 : possible 9 8 27 40 = false :=
  by decide +kernel

theorem pruned_9_8_27_30 : possible 9 8 27 30 = false :=
  by decide +kernel

theorem pruned_9_8_27_24 : possible 9 8 27 24 = false :=
  by decide +kernel

theorem pruned_9_8_27_15 : possible 9 8 27 15 = false :=
  by decide +kernel

theorem pruned_9_8_27_12 : possible 9 8 27 12 = false :=
  by decide +kernel

theorem pruned_9_8_27_10 : possible 9 8 27 10 = false :=
  by decide +kernel

theorem pruned_9_8_27_8 : possible 9 8 27 8 = false :=
  by decide +kernel

theorem pruned_9_8_27_5 : possible 9 8 27 5 = false :=
  by decide +kernel

theorem pruned_9_8_27_4 : possible 9 8 27 4 = false :=
  by decide +kernel

theorem pruned_9_8_27_3 : possible 9 8 27 3 = false :=
  by decide +kernel

theorem pruned_9_8_27_2 : possible 9 8 27 2 = false :=
  prune [(29,2),(31,7),(31,49)] (by decide +kernel)
    ⟨pruned_9_7_29_2,pruned_9_7_31_7,pruned_9_7_31_49,trivial⟩

theorem pruned_9_9_24_3 : possible 9 9 24 3 = false :=
  prune [(27,2),(27,3),(27,4),(27,5),(27,8),(27,10),(27,12),(27,15),(27,24),(27,30),(27,40),(27,60),(27,120)] (by decide +kernel)
    ⟨pruned_9_8_27_2,pruned_9_8_27_3,pruned_9_8_27_4,pruned_9_8_27_5,pruned_9_8_27_8,pruned_9_8_27_10,pruned_9_8_27_12,pruned_9_8_27_15,pruned_9_8_27_24,pruned_9_8_27_30,pruned_9_8_27_40,pruned_9_8_27_60,pruned_9_8_27_120,trivial⟩

theorem pruned_9_10_23_41 : possible 9 10 23 41 = false :=
  by decide +kernel

theorem pruned_9_10_22_5 : possible 9 10 22 5 = false :=
  prune [(24,3)] (by decide +kernel)
    ⟨pruned_9_9_24_3,trivial⟩

theorem pruned_9_10_21_26 : possible 9 10 21 26 = false :=
  by decide +kernel

theorem pruned_9_10_21_2 : possible 9 10 21 2 = false :=
  by decide +kernel

theorem pruned_9_11_19_74 : possible 9 11 19 74 = false :=
  by decide +kernel

theorem pruned_9_11_19_37 : possible 9 11 19 37 = false :=
  by decide +kernel

theorem pruned_9_11_19_2 : possible 9 11 19 2 = false :=
  prune [(21,2),(21,26),(22,5),(23,41)] (by decide +kernel)
    ⟨pruned_9_10_21_2,pruned_9_10_21_26,pruned_9_10_22_5,pruned_9_10_23_41,trivial⟩

theorem pruned_9_11_18_9 : possible 9 11 18 9 = false :=
  by decide +kernel

theorem pruned_9_11_17_14 : possible 9 11 17 14 = false :=
  by decide +kernel

theorem pruned_9_12_15_22 : possible 9 12 15 22 = false :=
  by decide +kernel

theorem pruned_9_12_15_11 : possible 9 12 15 11 = false :=
  by decide +kernel

theorem pruned_9_12_15_2 : possible 9 12 15 2 = false :=
  prune [(17,14),(18,9),(19,2),(19,37),(19,74)] (by decide +kernel)
    ⟨pruned_9_11_17_14,pruned_9_11_18_9,pruned_9_11_19_2,pruned_9_11_19_37,pruned_9_11_19_74,trivial⟩

theorem pruned_9_13_13_31 : possible 9 13 13 31 = false :=
  by decide +kernel

theorem pruned_9_13_12_15 : possible 9 13 12 15 = false :=
  by decide +kernel

theorem pruned_9_13_12_3 : possible 9 13 12 3 = false :=
  prune [(15,2),(15,11),(15,22)] (by decide +kernel)
    ⟨pruned_9_12_15_2,pruned_9_12_15_11,pruned_9_12_15_22,trivial⟩

theorem pruned_9_13_11_128 : possible 9 13 11 128 = false :=
  by decide +kernel

theorem pruned_9_14_11_928 : possible 9 14 11 928 = false :=
  by decide +kernel

theorem pruned_9_14_11_64 : possible 9 14 11 64 = false :=
  by decide +kernel

theorem pruned_9_14_11_58 : possible 9 14 11 58 = false :=
  by decide +kernel

theorem pruned_9_14_11_4 : possible 9 14 11 4 = false :=
  by decide +kernel

theorem pruned_9_14_10_7 : possible 9 14 10 7 = false :=
  by decide +kernel

theorem pruned_9_14_9_2 : possible 9 14 9 2 = false :=
  prune [(11,128),(12,3),(12,15),(13,31)] (by decide +kernel)
    ⟨pruned_9_13_11_128,pruned_9_13_12_3,pruned_9_13_12_15,pruned_9_13_13_31,trivial⟩

theorem pruned_9_15_9_27 : possible 9 15 9 27 = false :=
  by decide +kernel

theorem pruned_9_15_9_3 : possible 9 15 9 3 = false :=
  prune [(11,4),(11,58),(11,64),(11,928)] (by decide +kernel)
    ⟨pruned_9_14_11_4,pruned_9_14_11_58,pruned_9_14_11_64,pruned_9_14_11_928,trivial⟩

theorem pruned_9_15_7_100 : possible 9 15 7 100 = false :=
  by decide +kernel

theorem pruned_9_15_7_20 : possible 9 15 7 20 = false :=
  by decide +kernel

theorem pruned_9_15_7_4 : possible 9 15 7 4 = false :=
  prune [(9,2),(10,7)] (by decide +kernel)
    ⟨pruned_9_14_9_2,pruned_9_14_10_7,trivial⟩

theorem pruned_9_16_7_5 : possible 9 16 7 5 = false :=
  prune [(9,3)] (by decide +kernel)
    ⟨pruned_9_15_9_3,trivial⟩

theorem pruned_9_16_5_2 : possible 9 16 5 2 = false :=
  prune [(7,4),(7,20),(7,100),(9,27)] (by decide +kernel)
    ⟨pruned_9_15_7_4,pruned_9_15_7_20,pruned_9_15_7_100,pruned_9_15_9_27,trivial⟩

theorem pruned_9_17_3_14 : possible 9 17 3 14 = false :=
  by decide +kernel

theorem pruned_9_17_3_2 : possible 9 17 3 2 = false :=
  prune [(5,2),(7,5)] (by decide +kernel)
    ⟨pruned_9_16_5_2,pruned_9_16_7_5,trivial⟩

theorem pruned_9_18_0_9 : possible 9 18 0 9 = false :=
  prune [(3,2),(3,14)] (by decide +kernel)
    ⟨pruned_9_17_3_2,pruned_9_17_3_14,trivial⟩
end

section
theorem pruned_100_18_0_100 : possible 100 18 0 100 = false :=
  by decide +kernel

theorem pruned_99_18_0_99 : possible 99 18 0 99 = false :=
  by decide +kernel

theorem pruned_98_18_0_98 : possible 98 18 0 98 = false :=
  by decide +kernel

theorem pruned_97_18_0_97 : possible 97 18 0 97 = false :=
  by decide +kernel

theorem pruned_96_18_0_96 : possible 96 18 0 96 = false :=
  by decide +kernel

theorem pruned_95_18_0_95 : possible 95 18 0 95 = false :=
  by decide +kernel

theorem pruned_94_18_0_94 : possible 94 18 0 94 = false :=
  by decide +kernel

theorem pruned_93_18_0_93 : possible 93 18 0 93 = false :=
  by decide +kernel

theorem pruned_92_18_0_92 : possible 92 18 0 92 = false :=
  by decide +kernel

theorem pruned_91_18_0_91 : possible 91 18 0 91 = false :=
  by decide +kernel

theorem pruned_90_18_0_90 : possible 90 18 0 90 = false :=
  by decide +kernel

theorem pruned_89_18_0_89 : possible 89 18 0 89 = false :=
  by decide +kernel

theorem pruned_88_18_0_88 : possible 88 18 0 88 = false :=
  by decide +kernel

theorem pruned_87_18_0_87 : possible 87 18 0 87 = false :=
  by decide +kernel

theorem pruned_86_18_0_86 : possible 86 18 0 86 = false :=
  by decide +kernel

theorem pruned_85_18_0_85 : possible 85 18 0 85 = false :=
  by decide +kernel

theorem pruned_84_18_0_84 : possible 84 18 0 84 = false :=
  by decide +kernel

theorem pruned_83_18_0_83 : possible 83 18 0 83 = false :=
  by decide +kernel

theorem pruned_82_18_0_82 : possible 82 18 0 82 = false :=
  by decide +kernel

theorem pruned_81_18_0_81 : possible 81 18 0 81 = false :=
  by decide +kernel

theorem pruned_80_18_0_80 : possible 80 18 0 80 = false :=
  by decide +kernel

theorem pruned_79_18_0_79 : possible 79 18 0 79 = false :=
  by decide +kernel

theorem pruned_78_18_0_78 : possible 78 18 0 78 = false :=
  by decide +kernel

theorem pruned_77_18_0_77 : possible 77 18 0 77 = false :=
  by decide +kernel

theorem pruned_76_18_0_76 : possible 76 18 0 76 = false :=
  by decide +kernel

theorem pruned_75_18_0_75 : possible 75 18 0 75 = false :=
  by decide +kernel

theorem pruned_74_18_0_74 : possible 74 18 0 74 = false :=
  by decide +kernel

theorem pruned_73_18_0_73 : possible 73 18 0 73 = false :=
  by decide +kernel

theorem pruned_72_18_0_72 : possible 72 18 0 72 = false :=
  by decide +kernel

theorem pruned_71_18_0_71 : possible 71 18 0 71 = false :=
  by decide +kernel

theorem pruned_70_18_0_70 : possible 70 18 0 70 = false :=
  by decide +kernel

theorem pruned_69_18_0_69 : possible 69 18 0 69 = false :=
  by decide +kernel

theorem pruned_68_18_0_68 : possible 68 18 0 68 = false :=
  by decide +kernel

theorem pruned_67_18_0_67 : possible 67 18 0 67 = false :=
  by decide +kernel

theorem pruned_66_18_0_66 : possible 66 18 0 66 = false :=
  by decide +kernel

theorem pruned_65_18_0_65 : possible 65 18 0 65 = false :=
  by decide +kernel

theorem pruned_64_18_0_64 : possible 64 18 0 64 = false :=
  by decide +kernel

theorem pruned_63_18_0_63 : possible 63 18 0 63 = false :=
  by decide +kernel

theorem pruned_62_18_0_62 : possible 62 18 0 62 = false :=
  by decide +kernel

theorem pruned_61_18_0_61 : possible 61 18 0 61 = false :=
  by decide +kernel

theorem pruned_60_18_0_60 : possible 60 18 0 60 = false :=
  by decide +kernel

theorem pruned_59_18_0_59 : possible 59 18 0 59 = false :=
  by decide +kernel

theorem pruned_58_18_0_58 : possible 58 18 0 58 = false :=
  by decide +kernel

theorem pruned_57_18_0_57 : possible 57 18 0 57 = false :=
  by decide +kernel

theorem pruned_56_18_0_56 : possible 56 18 0 56 = false :=
  by decide +kernel

theorem pruned_55_18_0_55 : possible 55 18 0 55 = false :=
  by decide +kernel

theorem pruned_54_18_0_54 : possible 54 18 0 54 = false :=
  by decide +kernel

theorem pruned_53_18_0_53 : possible 53 18 0 53 = false :=
  by decide +kernel

theorem pruned_52_18_0_52 : possible 52 18 0 52 = false :=
  by decide +kernel

theorem pruned_51_18_0_51 : possible 51 18 0 51 = false :=
  by decide +kernel

theorem pruned_50_18_0_50 : possible 50 18 0 50 = false :=
  by decide +kernel

theorem pruned_49_18_0_49 : possible 49 18 0 49 = false :=
  by decide +kernel

theorem pruned_48_18_0_48 : possible 48 18 0 48 = false :=
  by decide +kernel

theorem pruned_47_18_0_47 : possible 47 18 0 47 = false :=
  by decide +kernel

theorem pruned_46_18_0_46 : possible 46 18 0 46 = false :=
  by decide +kernel

theorem pruned_45_18_0_45 : possible 45 18 0 45 = false :=
  by decide +kernel

theorem pruned_44_18_0_44 : possible 44 18 0 44 = false :=
  by decide +kernel

theorem pruned_43_18_0_43 : possible 43 18 0 43 = false :=
  by decide +kernel

theorem pruned_42_18_0_42 : possible 42 18 0 42 = false :=
  by decide +kernel

theorem pruned_41_18_0_41 : possible 41 18 0 41 = false :=
  by decide +kernel

theorem pruned_40_18_0_40 : possible 40 18 0 40 = false :=
  by decide +kernel

theorem pruned_39_18_0_39 : possible 39 18 0 39 = false :=
  by decide +kernel

theorem pruned_38_18_0_38 : possible 38 18 0 38 = false :=
  by decide +kernel

theorem pruned_37_18_0_37 : possible 37 18 0 37 = false :=
  by decide +kernel

theorem pruned_36_18_0_36 : possible 36 18 0 36 = false :=
  by decide +kernel

theorem pruned_35_18_0_35 : possible 35 18 0 35 = false :=
  by decide +kernel

theorem pruned_34_18_0_34 : possible 34 18 0 34 = false :=
  by decide +kernel

theorem pruned_33_18_0_33 : possible 33 18 0 33 = false :=
  by decide +kernel

theorem pruned_32_18_0_32 : possible 32 18 0 32 = false :=
  by decide +kernel

theorem pruned_31_18_0_31 : possible 31 18 0 31 = false :=
  by decide +kernel

theorem pruned_30_18_0_30 : possible 30 18 0 30 = false :=
  by decide +kernel

theorem pruned_29_18_0_29 : possible 29 18 0 29 = false :=
  by decide +kernel

theorem pruned_28_18_0_28 : possible 28 18 0 28 = false :=
  by decide +kernel

theorem pruned_27_18_0_27 : possible 27 18 0 27 = false :=
  by decide +kernel

theorem pruned_26_18_0_26 : possible 26 18 0 26 = false :=
  by decide +kernel

theorem pruned_25_18_0_25 : possible 25 18 0 25 = false :=
  by decide +kernel

theorem pruned_24_18_0_24 : possible 24 18 0 24 = false :=
  by decide +kernel

theorem pruned_23_18_0_23 : possible 23 18 0 23 = false :=
  by decide +kernel

theorem pruned_22_18_0_22 : possible 22 18 0 22 = false :=
  by decide +kernel

theorem pruned_21_18_0_21 : possible 21 18 0 21 = false :=
  by decide +kernel

theorem pruned_20_18_0_20 : possible 20 18 0 20 = false :=
  by decide +kernel

theorem pruned_19_18_0_19 : possible 19 18 0 19 = false :=
  by decide +kernel

theorem pruned_18_18_0_18 : possible 18 18 0 18 = false :=
  by decide +kernel

theorem pruned_17_18_0_17 : possible 17 18 0 17 = false :=
  by decide +kernel

theorem pruned_16_18_0_16 : possible 16 18 0 16 = false :=
  by decide +kernel

theorem pruned_15_18_0_15 : possible 15 18 0 15 = false :=
  by decide +kernel

theorem pruned_14_18_0_14 : possible 14 18 0 14 = false :=
  by decide +kernel

theorem pruned_13_18_0_13 : possible 13 18 0 13 = false :=
  by decide +kernel

theorem pruned_12_18_0_12 : possible 12 18 0 12 = false :=
  by decide +kernel

theorem pruned_11_18_0_11 : possible 11 18 0 11 = false :=
  by decide +kernel

theorem pruned_10_18_0_10 : possible 10 18 0 10 = false :=
  by decide +kernel

theorem pruned_8_9_24_320 : possible 8 9 24 320 = false :=
  by decide +kernel

theorem pruned_8_9_24_64 : possible 8 9 24 64 = false :=
  by decide +kernel

theorem pruned_8_9_23_39 : possible 8 9 23 39 = false :=
  by decide +kernel

theorem pruned_8_9_23_3 : possible 8 9 23 3 = false :=
  by decide +kernel

theorem pruned_8_9_22_2 : possible 8 9 22 2 = false :=
  by decide +kernel

theorem pruned_8_10_21_37 : possible 8 10 21 37 = false :=
  by decide +kernel

theorem pruned_8_10_20_36 : possible 8 10 20 36 = false :=
  by decide +kernel

theorem pruned_8_10_20_12 : possible 8 10 20 12 = false :=
  by decide +kernel

theorem pruned_8_10_20_4 : possible 8 10 20 4 = false :=
  prune [(22,2),(23,3),(23,39),(24,64),(24,320)] (by decide +kernel)
    ⟨pruned_8_9_22_2,pruned_8_9_23_3,pruned_8_9_23_39,pruned_8_9_24_64,pruned_8_9_24_320,trivial⟩

theorem pruned_8_11_20_9 : possible 8 11 20 9 = false :=
  by decide +kernel

theorem pruned_8_11_19_5 : possible 8 11 19 5 = false :=
  by decide +kernel

theorem pruned_8_11_18_34 : possible 8 11 18 34 = false :=
  by decide +kernel

theorem pruned_8_11_18_2 : possible 8 11 18 2 = false :=
  prune [(20,4),(20,12),(20,36),(21,37)] (by decide +kernel)
    ⟨pruned_8_10_20_4,pruned_8_10_20_12,pruned_8_10_20_36,pruned_8_10_21_37,trivial⟩

theorem pruned_8_12_16_2 : possible 8 12 16 2 = false :=
  prune [(18,2),(18,34),(19,5),(20,9)] (by decide +kernel)
    ⟨pruned_8_11_18_2,pruned_8_11_18_34,pruned_8_11_19_5,pruned_8_11_20_9,trivial⟩

theorem pruned_8_12_14_30 : possible 8 12 14 30 = false :=
  by decide +kernel

theorem pruned_8_12_14_6 : possible 8 12 14 6 = false :=
  by decide +kernel

theorem pruned_8_13_12_2 : possible 8 13 12 2 = false :=
  prune [(14,6),(14,30),(16,2)] (by decide +kernel)
    ⟨pruned_8_12_14_6,pruned_8_12_14_30,pruned_8_12_16_2,trivial⟩

theorem pruned_8_14_9_25 : possible 8 14 9 25 = false :=
  by decide +kernel

theorem pruned_8_14_9_5 : possible 8 14 9 5 = false :=
  by decide +kernel

theorem pruned_8_14_8_48 : possible 8 14 8 48 = false :=
  by decide +kernel

theorem pruned_8_14_8_16 : possible 8 14 8 16 = false :=
  prune [(12,2)] (by decide +kernel)
    ⟨pruned_8_13_12_2,trivial⟩

theorem pruned_8_15_8_24 : possible 8 15 8 24 = false :=
  by decide +kernel

theorem pruned_8_15_7_23 : possible 8 15 7 23 = false :=
  by decide +kernel

theorem pruned_8_15_6_2 : possible 8 15 6 2 = false :=
  prune [(8,16),(8,48),(9,5),(9,25)] (by decide +kernel)
    ⟨pruned_8_14_8_16,pruned_8_14_8_48,pruned_8_14_9_5,pruned_8_14_9_25,trivial⟩

theorem pruned_8_16_5_7 : possible 8 16 5 7 = false :=
  by decide +kernel

theorem pruned_8_16_4_4 : possible 8 16 4 4 = false :=
  prune [(6,2),(7,23),(8,24)] (by decide +kernel)
    ⟨pruned_8_15_6_2,pruned_8_15_7_23,pruned_8_15_8_24,trivial⟩

theorem pruned_8_17_2_6 : possible 8 17 2 6 = false :=
  prune [(4,4),(5,7)] (by decide +kernel)
    ⟨pruned_8_16_4_4,pruned_8_16_5_7,trivial⟩

theorem pruned_8_18_0_8 : possible 8 18 0 8 = false :=
  prune [(2,6)] (by decide +kernel)
    ⟨pruned_8_17_2_6,trivial⟩

theorem pruned_7_18_0_7 : possible 7 18 0 7 = false :=
  by decide +kernel

theorem pruned_6_18_0_6 : possible 6 18 0 6 = false :=
  by decide +kernel

theorem pruned_5_17_2_3 : possible 5 17 2 3 = false :=
  by decide +kernel

theorem pruned_5_18_0_5 : possible 5 18 0 5 = false :=
  prune [(2,3)] (by decide +kernel)
    ⟨pruned_5_17_2_3,trivial⟩

theorem pruned_4_17_4_12 : possible 4 17 4 12 = false :=
  by decide +kernel

theorem pruned_4_17_3_11 : possible 4 17 3 11 = false :=
  by decide +kernel

theorem pruned_4_17_2_10 : possible 4 17 2 10 = false :=
  by decide +kernel

theorem pruned_4_17_2_2 : possible 4 17 2 2 = false :=
  by decide +kernel

theorem pruned_4_18_0_4 : possible 4 18 0 4 = false :=
  prune [(2,2),(2,10),(3,11),(4,12)] (by decide +kernel)
    ⟨pruned_4_17_2_2,pruned_4_17_2_10,pruned_4_17_3_11,pruned_4_17_4_12,trivial⟩

theorem pruned_3_17_3_3 : possible 3 17 3 3 = false :=
  by decide +kernel

theorem pruned_3_18_0_3 : possible 3 18 0 3 = false :=
  prune [(3,3)] (by decide +kernel)
    ⟨pruned_3_17_3_3,trivial⟩

theorem pruned_2_16_6_80 : possible 2 16 6 80 = false :=
  by decide +kernel

theorem pruned_2_16_6_16 : possible 2 16 6 16 = false :=
  by decide +kernel

theorem pruned_2_16_4_2 : possible 2 16 4 2 = false :=
  by decide +kernel

theorem pruned_2_17_3_7 : possible 2 17 3 7 = false :=
  by decide +kernel

theorem pruned_2_17_2_12 : possible 2 17 2 12 = false :=
  by decide +kernel

theorem pruned_2_17_2_4 : possible 2 17 2 4 = false :=
  prune [(4,2),(6,16),(6,80)] (by decide +kernel)
    ⟨pruned_2_16_4_2,pruned_2_16_6_16,pruned_2_16_6_80,trivial⟩

theorem pruned_2_18_0_2 : possible 2 18 0 2 = false :=
  prune [(2,4),(2,12),(3,7)] (by decide +kernel)
    ⟨pruned_2_17_2_4,pruned_2_17_2_12,pruned_2_17_3_7,trivial⟩
end

section
def sweep (k : ℕ) : ℕ → Prop
  | 0 => True
  | l+1 => possible k 18 0 k = false ∧ sweep (k+1) l

theorem sweep_all : sweep 2 99 :=
  ⟨pruned_2_18_0_2,pruned_3_18_0_3,pruned_4_18_0_4,pruned_5_18_0_5,
    pruned_6_18_0_6,pruned_7_18_0_7,pruned_8_18_0_8,pruned_9_18_0_9,
    pruned_10_18_0_10,pruned_11_18_0_11,pruned_12_18_0_12,pruned_13_18_0_13,
    pruned_14_18_0_14,pruned_15_18_0_15,pruned_16_18_0_16,pruned_17_18_0_17,
    pruned_18_18_0_18,pruned_19_18_0_19,pruned_20_18_0_20,pruned_21_18_0_21,
    pruned_22_18_0_22,pruned_23_18_0_23,pruned_24_18_0_24,pruned_25_18_0_25,
    pruned_26_18_0_26,pruned_27_18_0_27,pruned_28_18_0_28,pruned_29_18_0_29,
    pruned_30_18_0_30,pruned_31_18_0_31,pruned_32_18_0_32,pruned_33_18_0_33,
    pruned_34_18_0_34,pruned_35_18_0_35,pruned_36_18_0_36,pruned_37_18_0_37,
    pruned_38_18_0_38,pruned_39_18_0_39,pruned_40_18_0_40,pruned_41_18_0_41,
    pruned_42_18_0_42,pruned_43_18_0_43,pruned_44_18_0_44,pruned_45_18_0_45,
    pruned_46_18_0_46,pruned_47_18_0_47,pruned_48_18_0_48,pruned_49_18_0_49,
    pruned_50_18_0_50,pruned_51_18_0_51,pruned_52_18_0_52,pruned_53_18_0_53,
    pruned_54_18_0_54,pruned_55_18_0_55,pruned_56_18_0_56,pruned_57_18_0_57,
    pruned_58_18_0_58,pruned_59_18_0_59,pruned_60_18_0_60,pruned_61_18_0_61,
    pruned_62_18_0_62,pruned_63_18_0_63,pruned_64_18_0_64,pruned_65_18_0_65,
    pruned_66_18_0_66,pruned_67_18_0_67,pruned_68_18_0_68,pruned_69_18_0_69,
    pruned_70_18_0_70,pruned_71_18_0_71,pruned_72_18_0_72,pruned_73_18_0_73,
    pruned_74_18_0_74,pruned_75_18_0_75,pruned_76_18_0_76,pruned_77_18_0_77,
    pruned_78_18_0_78,pruned_79_18_0_79,pruned_80_18_0_80,pruned_81_18_0_81,
    pruned_82_18_0_82,pruned_83_18_0_83,pruned_84_18_0_84,pruned_85_18_0_85,
    pruned_86_18_0_86,pruned_87_18_0_87,pruned_88_18_0_88,pruned_89_18_0_89,
    pruned_90_18_0_90,pruned_91_18_0_91,pruned_92_18_0_92,pruned_93_18_0_93,
    pruned_94_18_0_94,pruned_95_18_0_95,pruned_96_18_0_96,pruned_97_18_0_97,
    pruned_98_18_0_98,pruned_99_18_0_99,pruned_100_18_0_100,trivial⟩

theorem sweep_at {k l i : ℕ} (h : sweep k l) (hl : k ≤ i) (hu : i < k+l) :
    possible i 18 0 i = false := by
  induction l generalizing k with
  | zero => omega
  | succ l ih =>
    rw [sweep] at h
    rcases eq_or_lt_of_le hl with rfl|h₀
    · exact h.1
    exact ih h.2 h₀ (by omega)

theorem pruned {k : ℕ} (hk : 1 < k) (hk' : k ≤ 100) :
    possible k 18 0 k = false := sweep_at sweep_all hk (by omega)
end

section
-- The first main conclusion. Every hit has a multiplier above B at some position from k*p-72 to
-- k*p.
variable {p U V B k : ℕ}

def bounded (k p B : ℕ) := ∀ n r, n+r=k*p → r ≤ 72 → d n ≤ B

theorem Context.survives (f : Context p U V B) (hk : 1 < k) (h : k ≤ 100)
    (hc : bounded k p B) {a n r : ℕ} (hn : n+r=k*p) (hl : r+4*a ≤ 72)
    (hd : 1 < d n) : possible k a r (d n) = true := by
  induction a generalizing n r with
  | zero => rfl
  | succ a ih =>
    have hp := f.size
    have hz := Nat.mul_le_mul_right p (show 1 ≤ k by omega)
    obtain ⟨m,j,t,e⟩ := prev (by omega) hd
    have hj := e.caps
    have he := e.eqn
    have hr : m + (r+j) = k*p := by omega
    obtain ⟨h₀,h₁⟩ := f.test e hk h hn (by omega) (hc _ _ hr (by omega))
    exact can_enter e hk h₀ h₁ (ih hr (by omega) e.left)

theorem Context.escape (f : Context p U V B) (hk : 1 < k) (he : b (k*p)=p) :
    ∃ n r, n+r=k*p ∧ r ≤ 72 ∧ B < d n := by
  by_contra! hf
  have hc : bounded k p B := hf
  have hs := f.size
  have hz := Nat.mul_le_mul_right p (show 1 ≤ k by omega)
  have hd := hit (by omega) hk he
  have hk' : 1 < d (k*p) := by omega
  obtain ⟨m,j,t,e⟩ := prev (by omega) hk'
  have hj := e.caps
  have hm := e.eqn
  obtain ⟨s,i,u,v⟩ := prev (by omega) e.left
  have hii := v.caps
  have hh := v.eqn
  have hl := f.small e v (hc m j hm.symm (by omega))
    (hc s (i+j) (by omega) (by omega)) rfl he hk
  have ht := f.survives hk hl hc (a := 18) (r := 0) (Nat.add_zero _) (by decide) hk'
  rw [hd,pruned hk hl] at ht
  contradiction
end

section
-- Eliminate the exceptional output one by induction and a direct initial segment check.
theorem fall {n : ℕ} (hn : 0 < n) (hd : 1 < d n) : b n ≤ n := by
  have h := Nat.mul_le_mul_right (b n) (show 1 ≤ d n from hd.le)
  rwa [one_mul,restored hn hd] at h

def clean : ℕ → ℕ → ℕ → Bool
  | 0, _, x => decide (1 < x)
  | l+1, i, x => decide (1 < x) && clean l (i+1) (advance (i+1) x)

theorem clean_ok {n l i : ℕ} (h : clean l i (b i) = true) (h₁ : i ≤ n) (h₂ : n ≤ i+l) :
    1 < b n := by
  induction l generalizing i with
  | zero =>
    rw [clean,decide_eq_true_eq] at h
    rwa [show n=i by omega]
  | succ l ih =>
    have he : advance (i+1) (b i) = b (i+1) := by rw [b,advance]
    rw [clean,Bool.and_eq_true,decide_eq_true_eq,he] at h
    rcases eq_or_lt_of_le h₁ with rfl|h₃
    · exact h.1
    exact ih h.2 h₃ (by omega)

theorem above (n : ℕ) : 1 < b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hl : n ≤ 208
    · exact clean_ok (i := 0) (l := 208) (by decide +kernel) (by omega) (by omega)
    have hn : 0 < n := by omega
    have hd := d_pos hn
    by_contra! hf
    have hn' : b n = 1 := by have := b_pos n; omega
    have hz : 1 < d n := by
      by_contra! h
      have := added hn (by omega)
      omega
    have h₀ := restored hn hz
    rw [hn',mul_one] at h₀
    obtain ⟨m,j,t,h⟩ := prev (by omega) hz
    have h₁ := h.rise
    have h₂ := h.caps
    have hp := ih m h₁
    have hp' := fall h.pos h.left
    have he := h.congr.eq_of_lt_of_lt (by omega) (by omega)
    have hu := linear_bound h.pos hp
    have hw := Nat.mul_le_mul (show d m ≤ 34 by omega) (show b m ≤ 6 by omega)
    rw [restored h.pos h.left] at hw
    have := h.eqn
    omega
end

section
-- Encode a segment, latest step first, by pairs of gap and multiplier. The earliest multiplier
-- is specified separately.
abbrev Word := List (ℕ × ℕ)

inductive Run : ℕ → ℕ → Word → Prop where
  | nil {n : ℕ} (hn : 0 < n) (hd : 1 < d n) : Run n n []
  | add {s m n j t : ℕ} {L : Word} (h : Link m n j t) (f : Run s m L) :
      Run s n ((j,d n)::L)

def head (g : ℕ) : Word → ℕ
  | [] => g
  | (_,h)::_ => h

variable {s m n j t : ℕ} {L : Word}

theorem Run.basics (e : Run s n L) : 0 < s ∧ 1 < d s ∧ s ≤ n ∧
    1 < d n ∧ n ≤ s+4*L.length ∧ head (d s) L = d n := by
  induction e with
  | nil hp hd => exact ⟨hp,hd,le_rfl,hd,by simp,rfl⟩
  | add h _ ih =>
    have := h.rise
    have := h.eqn
    have := h.caps
    rw [List.length_cons]
    exact ⟨ih.1,ih.2.1,by omega,h.right,by omega,rfl⟩

theorem Link.eight (h : Link m n j t) : d n ≤ 8*d m := by
  have := h.bound
  have := h.left
  omega

theorem Run.growth (e : Run s n L) : d n ≤ 8^L.length * d s := by
  induction e with
  | nil => simp
  | add h _ ih =>
    rw [List.length_cons,pow_succ',mul_assoc]
    exact h.eight.trans (Nat.mul_le_mul_left 8 ih)

theorem trace_back (l : ℕ) (hn : 4*l < n) (hd : 1 < d n) :
    ∃ s L, Run s n L ∧ L.length=l := by
  induction l generalizing n with
  | zero => exact ⟨n,[],.nil (by omega) hd,rfl⟩
  | succ l ih =>
    obtain ⟨m,j,t,h⟩ := prev (by omega) hd
    have := h.eqn
    have := h.caps
    obtain ⟨s,L,e,hL⟩ := ih (n := m) (by omega) h.left
    exact ⟨s,_,.add h e,by rw [List.length_cons,hL]⟩
end

section
-- Relative to a fixed modulus M, only x/gcd(x,M) remains as a divisibility constraint on the
-- quotient of a difference by M.
def remnant (M x : ℕ) := x / x.gcd M

variable {p U V M x y z a b s m n k r : ℕ} {L : Word}

theorem remnant_dvd (M x : ℕ) : remnant M x ∣ x :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem remnant_pos (M : ℕ) (hx : 0 < x) : 0 < remnant M x :=
  Nat.pos_of_dvd_of_pos (remnant_dvd _ _) hx

theorem remnant_eq (M x : ℕ) : x.gcd M * remnant M x = x :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem remnant_of_dvd (hx : 0 < x) (hd : x ∣ M*y) : remnant M x ∣ y := by
  have hp := Nat.gcd_pos_of_pos_left M hx
  apply (Nat.coprime_div_gcd_div_gcd hp).dvd_of_dvd_mul_left
  apply (Nat.mul_dvd_mul_iff_left hp).mp
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left x M),← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right x M)]
  exact hd

theorem gcd_product (a b x : ℕ) : x.gcd (a*b) ∣ x.gcd a * x.gcd b := by
  obtain ⟨u,v,ha,hb,he⟩ := Nat.dvd_mul.mp (Nat.gcd_dvd_right x (a*b))
  have hx : u*v ∣ x := he ▸ Nat.gcd_dvd_left _ _
  rw [←he]
  exact Nat.mul_dvd_mul (Nat.dvd_gcd ((dvd_mul_right _ _).trans hx) ha)
    (Nat.dvd_gcd ((dvd_mul_left _ _).trans hx) hb)

def mass (M : ℕ) : Word → ℕ
  | [] => 1
  | (_,x)::xs => remnant M x * mass M xs

def period (M : ℕ) : Word → ℕ
  | [] => 1
  | (_,x)::xs => (remnant M x).lcm (period M xs)

theorem period_dvd (M : ℕ) (L : Word) : period M L ∣ mass M L := by
  induction L with
  | nil => exact dvd_rfl
  | cons z L ih =>
    rcases z with ⟨j,g⟩
    rw [period,mass]
    exact Nat.lcm_dvd (dvd_mul_right _ _) (ih.trans (dvd_mul_left _ _))

theorem Run.mass_pos (e : Run s n L) (M : ℕ) : 0 < mass M L := by
  induction e with
  | nil => exact Nat.zero_lt_one
  | add h _ ih =>
    rw [mass]
    exact Nat.mul_pos (remnant_pos M (by have := h.right; omega)) ih
end

section
-- Equal records force one progression. The loss on taking an lcm is bounded independently of the
-- scale since distinct nearby multipliers have gcd bounded by the distance.
variable {M x s n s' n' j g : ℕ} {L : Word}

theorem Run.uncons (e : Run s n ((j,g)::L)) : g = d n ∧
    ∃ m t, Link m n j t ∧ Run s m L := by
  cases e with
  | add h f => exact ⟨rfl,_,_,h,f⟩

theorem period_aligned (e : Run s n L) (f : Run s' n' L) (h : n'=n+M*x) :
    period M L ∣ x := by
  induction L generalizing s n s' n' with
  | nil => exact one_dvd _
  | cons a L ih =>
    rcases a with ⟨j,g⟩
    obtain ⟨hg,m,t,u,e⟩ := e.uncons
    obtain ⟨hg',m',t',v,f⟩ := f.uncons
    rw [period]
    have he := u.eqn
    have hf := v.eqn
    refine Nat.lcm_dvd (remnant_of_dvd (by have := u.right; omega) ?_)
      (ih e f (by omega))
    have h₀ : g ∣ n := by rw [hg]; exact div_n _
    have h₁ : g ∣ n' := by rw [hg']; exact div_n _
    rw [h] at h₁
    exact (Nat.dvd_add_right h₀).mp h₁

theorem Run.overlap (e : Run s n L) (h : n < n') (hl : n' ≤ s+256) (hx : x ∣ n') :
    x.gcd (mass M L) ≤ 256^L.length := by
  induction e with
  | nil => simp [mass]
  | @add m n j t L u f ih =>
    have hs := u.rise
    have hh := f.basics
    have hd : x.gcd (remnant M (d n)) ∣ n :=
      (Nat.gcd_dvd_right _ _).trans ((remnant_dvd _ _).trans (div_n _))
    have hw := Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans hx) hd
    have hb := Nat.le_of_dvd (by omega : 0 < n'-n) hw
    rw [mass,List.length_cons,pow_succ']
    have h₀ := (remnant_pos M (show 0 < d n by have := u.right; omega))
    have h₁ := f.mass_pos M
    have hp : 0 < x.gcd (remnant M (d n)) * x.gcd (mass M L) :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_right _ h₀) (Nat.gcd_pos_of_pos_right _ h₁)
    exact (Nat.le_of_dvd hp (gcd_product _ _ _)).trans
      (Nat.mul_le_mul (by omega) (ih (hs.trans h)))

theorem Run.period_pos (e : Run s n L) (M : ℕ) : 0 < period M L :=
  Nat.pos_of_dvd_of_pos (period_dvd _ _) (e.mass_pos M)

theorem Run.loss (e : Run s n L) (hl : L.length ≤ 64) (M : ℕ) :
    mass M L ≤ (256^64)^L.length * period M L := by
  induction e with
  | nil => simp [mass,period]
  | @add m n j t L u f ih =>
    rw [List.length_cons] at hl
    have hs := (Run.add u f).basics
    rw [List.length_cons] at hs
    have hd : remnant M (d n) ∣ n := (remnant_dvd _ _).trans (div_n _)
    have ha := f.overlap (M := M) u.rise (by omega) hd
    have h₁ := Nat.gcd_dvd_gcd_of_dvd_right (remnant M (d n)) (period_dvd M L)
    have h₂ := Nat.gcd_pos_of_pos_right (remnant M (d n)) (f.mass_pos M)
    have hu : (remnant M (d n)).gcd (period M L) ≤ 256^64 :=
      ((Nat.le_of_dvd h₂ h₁).trans ha).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rw [mass,period,List.length_cons,pow_succ]
    calc
      _ ≤ remnant M (d n) * ((256^64)^L.length * period M L) :=
        Nat.mul_le_mul_left _ (ih (by omega))
      _ = (256^64)^L.length * (remnant M (d n) * period M L) := by ac_rfl
      _ = (256^64)^L.length * ((remnant M (d n)).gcd (period M L) *
          (remnant M (d n)).lcm (period M L)) := by rw [Nat.gcd_mul_lcm]
      _ ≤ _ := by rw [←mul_assoc]; gcongr
end

section
-- At a pair of adjacent divisions the parts shared with U have product dividing j*(2*k+r+j+t*g).
-- Thus, when both 2-parts are small, the new constraints gain a factor comparable to the last
-- multiplier.
variable {p U V A m n j t k r : ℕ}

theorem common_divisor {x y i g h : ℕ} (hx : x ∣ i) (hx' : x ∣ t*g+j)
    (hy : y ∣ g) (hy' : y ∣ i+j) (hh : h=x*y) : h ∣ j*(i+j+t*g) := by
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hy'
  have hd : x ∣ j*(b+t*a) := by
    have he : i*(t*a)+j*(b+t*a)=b*(t*g+j) := by
      calc
        _ = (i+j)*(t*a)+b*j := by ring
        _ = _ := by rw [hb,ha];ring
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left hx (t*a))).mp
    rw [he]
    exact dvd_mul_of_dvd_right hx' _
  rw [hh,hb,ha,show j*(y*b+t*(y*a))=j*(b+t*a)*y by ring]
  exact Nat.mul_dvd_mul hd dvd_rfl

theorem Class.pair_low (f : Class p U V) (e : Link m n j t)
    (he : n+r=k*p) (hk : 0 < k) (hA : k+r+1 ≤ A*d n) :
    (d n).gcd U * (d m).gcd U ≤ (64*A+40)*d m := by
  have hi := f.low (div_n n) he
  have hs := e.eqn
  have hh := f.low (div_n m) (show m+(r+j)=k*p by omega)
  rw [←add_assoc] at hh
  have hd := common_divisor hi ((Nat.gcd_dvd_left _ _).trans e.divisor)
    (Nat.gcd_dvd_left _ _) hh rfl
  have h₀ := e.caps
  have h₁ := e.left
  have h₂ := Nat.mul_le_mul_left A e.eight
  rw [mul_left_comm A 8] at h₂
  have ht : t*d m ≤ 6*d m := Nat.mul_le_mul_right _ (by omega)
  refine (Nat.le_of_dvd (by have : 0 < j := (by omega); positivity) hd).trans ?_
  refine (Nat.mul_le_mul_right _ (show j ≤ 4 by omega)).trans ?_
  rw [add_mul,mul_assoc]
  omega

theorem Class.reassemble (f : Class p U V) (x : ℕ) :
    x.gcd U * x.gcd V * remnant (U*V) x = x := by
  rw [← f.coprime.gcd_mul,remnant_eq]

def cost (A : ℕ) := (64*A+40)*(12*12)

theorem Class.pair_bound (f : Class p U V) (e : Link m n j t)
    (he : n+r=k*p) (hk : 0 < k) (hA : k+r+1 ≤ A*d n)
    (h₁ : (d n).gcd V ≤ 12) (h₂ : (d m).gcd V ≤ 12) :
    d n ≤ cost A*(remnant (U*V) (d n)*remnant (U*V) (d m)) := by
  apply Nat.le_of_mul_le_mul_right _ (d_pos e.pos)
  calc
    _ = ((d n).gcd U * (d m).gcd U) * ((d n).gcd V * (d m).gcd V) *
        (remnant (U*V) (d n)*remnant (U*V) (d m)) := by
      conv_lhs => rw [← f.reassemble (d n), ← f.reassemble (d m)]
      ac_rfl
    _ ≤ ((64*A+40)*d m)*(12*12)*(remnant (U*V) (d n)*remnant (U*V) (d m)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (f.pair_low e he hk hA)
        (Nat.mul_le_mul h₁ h₂))
    _ = _ := by unfold cost; ac_rfl
end

section
-- Among four consecutive divisions at most one multiplier can be divisible by 16. One of the two
-- disjoint pairs is therefore usable.
variable {p U V A a b c e j t i u l v k r : ℕ}

theorem Class.spare (f : Class p U V) (ha : a < b) (hb : b ≤ a+12)
    (hg : 12 < (d b).gcd V) : (d a).gcd V ≤ 12 := by
  rcases f.two_gap (div_n a) (div_n b) (Nat.add_sub_of_le ha.le).symm
    (by omega) with h|h <;> omega

theorem factor_four {x y z w q g C : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hw : 0 < w) (he : q ≤ 64*g)
    (h : q ≤ C*(x*y) ∨ g ≤ C*(z*w)) : q ≤ (64*C)*(x*(y*(z*w))) := by
  rw [←mul_assoc y,←mul_assoc x,←mul_assoc x]
  rcases h with h | h
  · exact h.trans (Nat.mul_le_mul (by omega) (by
      exact (Nat.le_mul_of_pos_right _ hz).trans (Nat.le_mul_of_pos_right _ hw)))
  apply he.trans
  have h' := Nat.mul_le_mul_left 64 h
  rw [←mul_assoc] at h'
  refine h'.trans (Nat.mul_le_mul_left _ ?_)
  rw [mul_assoc (x*y)]
  exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hx hy)

theorem Class.four (f : Class p U V)
    (h : Link b a j t) (h' : Link c b i u) (h'' : Link e c l v)
    (he : a+r=k*p) (hk : 0 < k) (hA : k+r+300 ≤ A*d a) :
    d a ≤ (64*cost (A*64)) *
      (remnant (U*V) (d a)*(remnant (U*V) (d b)*
        (remnant (U*V) (d c)*remnant (U*V) (d e)))) := by
  have ha := h.rise
  have hb := h'.rise
  have hc := h''.rise
  have h₀ := h.eqn
  have h₁ := h'.eqn
  have h₂ := h''.eqn
  have _ := h.caps
  have _ := h'.caps
  have _ := h''.caps
  have hu : d a ≤ 64*d c := by have := h.eight; have := h'.eight; omega
  refine factor_four (remnant_pos _ (by have := h.right; omega))
    (remnant_pos _ (d_pos h.pos)) (remnant_pos _ (d_pos h'.pos))
    (remnant_pos _ (d_pos h''.pos)) hu ?_
  by_cases hy : (d a).gcd V ≤ 12 ∧ (d b).gcd V ≤ 12
  · left
    exact f.pair_bound h he hk (by
      have hw : d a ≤ 64*d a := by omega
      rw [mul_assoc]
      exact le_trans (by omega : k+r+1 ≤ A*d a) (Nat.mul_le_mul_left _ hw)) hy.1 hy.2
  right
  refine f.pair_bound h'' (r := r+j+i) (by omega) hk ?_ ?_ ?_
  · rw [mul_assoc]
    exact le_trans (by omega : k+(r+j+i)+1 ≤ A*d a) (Nat.mul_le_mul_left _ hu)
  · by_cases hx : 12 < (d a).gcd V
    · exact f.spare (by omega) (by omega) hx
    exact f.spare (by omega) (by omega) (by omega : 12 < (d b).gcd V)
  by_cases hx : 12 < (d a).gcd V
  · exact f.spare (by omega) (by omega) hx
  exact f.spare (by omega) (by omega) (by omega : 12 < (d b).gcd V)
end

section
-- Iterate the four-step estimate. There is no dependence on M in the resulting constant.
theorem run_cost (A q : ℕ) : ∃ C : ℕ, ∀ {p U V s n k r : ℕ} {L : Word},
    Class p U V → Run s n L → L.length = 4*q →
    n+r=k*p → 0 < k → k+r+300 ≤ A*d n →
    (d n)^q ≤ C*mass (U*V) L := by
  induction q generalizing A with
  | zero =>
    refine ⟨1,?_⟩
    intro p U V s n k r L f e _ _ _ _
    rw [one_mul,pow_zero]
    exact e.mass_pos _
  | succ q ih =>
    obtain ⟨C,ih⟩ := ih ((A+16)*4096)
    refine ⟨(64*cost (A*64))*(4096^q*C),?_⟩
    intro p U V s n k r L f e hl hn hk ha
    cases e with
    | nil => simp at hl
    | @add m n j t L h e =>
      cases e with
      | nil => simp at hl; omega
      | @add b m i u L h' e =>
        cases e with
        | nil => simp at hl; omega
        | @add c b w v L h'' e =>
          cases e with
          | nil => simp at hl; omega
          | @add a c l z L h₃ e =>
            simp only [List.length_cons] at hl
            have hw := f.four h h' h'' hn hk ha
            have hs : n ≤ a+16 := by
              have := h.eqn; have := h'.eqn; have := h''.eqn; have := h₃.eqn
              have := h.caps; have := h'.caps; have := h''.caps; have := h₃.caps
              omega
            have hd : d n ≤ 4096*d a := by
              have := h.eight; have := h'.eight; have := h''.eight; have := h₃.eight
              omega
            have he : a+(r+(n-a))=k*p := by
              have := h.rise; have := h'.rise; have := h''.rise; have := h₃.rise
              omega
            have hh : k+(r+(n-a))+300 ≤ (A+16)*4096*d a := by
              have h₀ := Nat.mul_le_mul_left (A+16) hd
              rw [←mul_assoc] at h₀
              have := h.right
              rw [add_mul] at h₀
              omega
            have hu := ih f e (by omega) he hk hh
            have hx := Nat.pow_le_pow_left hd q
            rw [mul_pow] at hx
            have hy := hx.trans (Nat.mul_le_mul_left _ hu)
            rw [pow_succ',mass,mass,mass,mass]
            exact (Nat.mul_le_mul hw hy).trans (le_of_eq (by ac_rfl))
end

section
-- Sixty-four steps yield an additional modulus of size at least a constant times t^120, provided
-- the last multiplier is at least t^8.
def extra (M k : ℕ) (L : Word) := remnant k (period M L)

theorem spread : ∃ C : ℕ, 0 < C ∧ ∀ {p U V s n k r t : ℕ} {L : Word},
    Class p U V → Run s n L → L.length = 64 →
    n+r=k*p → 0 < k → k ≤ d n → r ≤ 256*d n → t^8 ≤ d n →
    t^120 ≤ C*extra (U*V) k L := by
  obtain ⟨A,ha⟩ := run_cost 600 16
  refine ⟨(A+1)*(256^64)^64,by positivity,?_⟩
  intro p U V s n k r t L f e hl he hk h₁ h₂ ht
  have hb := ha f e hl he hk (by omega)
  have hu := e.loss hl.le (U*V)
  rw [hl] at hu
  have hc : period (U*V) L ≤ d n * extra (U*V) k L := calc
    _ = (period (U*V) L).gcd k * extra (U*V) k L := (remnant_eq _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_of_dvd hk (Nat.gcd_dvd_right _ _)).trans h₁)
  calc
    _ = (t^8)^15 := by rw [←pow_mul]
    _ ≤ (d n)^15 := Nat.pow_le_pow_left ht _
    _ ≤ _ := by
      apply Nat.le_of_mul_le_mul_right _ (hk.trans_le h₁)
      rw [←pow_succ]
      refine (hb.trans (Nat.mul_le_mul (Nat.le_succ A)
        (hu.trans (Nat.mul_le_mul_left _ hc)))).trans ?_
      exact le_of_eq (by rw [Nat.succ_eq_add_one]; ac_rfl)

theorem align {p p' M s s' n n' k r : ℕ} {L : Word} (e : Run s n L) (e' : Run s' n' L)
    (he : n+r=k*p) (he' : n'+r=k*p') (hp : p ≡ p' [MOD M]) :
    p ≡ p' [MOD M*extra M k L] := by
  wlog h : p ≤ p' generalizing p p' n n' s s'
  · exact (this e' e he' he hp.symm (le_of_not_ge h)).symm
  obtain ⟨x,hx⟩ := (Nat.modEq_iff_dvd' h).mp hp
  have h₀ : p'=p+M*x := by omega
  have hn : n'=n+M*(k*x) := by rw [h₀,mul_add,mul_left_comm k M] at he'; omega
  have hd := remnant_of_dvd (e.period_pos M) (period_aligned e e' hn)
  rw [Nat.modEq_iff_dvd' h,hx]
  exact Nat.mul_dvd_mul_left _ hd
end

section
-- Starting from a large multiplier h, look back 64 steps. If the earliest multiplier exceeds
-- h^2, restart there. The index decreases strictly.
structure Spot (T p k n r : ℕ) : Prop where
  eqn : n+r=k*p
  high : T^20 ≤ d n
  one : 1 < k
  small : k ≤ d n
  type : k = d n ∨ k^2 ≤ d n
  near : r ≤ 256*d n
  shift : r^16 ≤ 256^16*d n

variable {p U V T k n r s : ℕ} {L : Word}

theorem begin_at (f : Context p U V (T^40)) (hk : 1 < k) (he : b (k*p)=p) :
    ∃ n r, Spot T p k n r := by
  by_cases hl : T^20 ≤ k
  · have hd := hit (by have := f.size; omega : 0 < p) hk he
    exact ⟨k*p,0,rfl,by omega,hk,by omega,.inl hd.symm,by omega,by simp⟩
  obtain ⟨n,r,hn,hr,hd⟩ := f.escape hk he
  have ht := f.pos
  have hh : k^2 ≤ d n :=
    (Nat.pow_le_pow_left (le_of_not_ge hl) 2).trans (by rw [←pow_mul]; exact hd.le)
  have hz : k ≤ k^2 := by simpa using Nat.pow_le_pow_right (show 0 < k by omega) (by decide : 1 ≤ 2)
  have hT : 0 < T := by by_contra! h; rw [Nat.eq_zero_of_le_zero h] at ht; contradiction
  have ha : T^20 ≤ T^40 := Nat.pow_le_pow_right (by omega)
    (by decide : 20 ≤ 40)
  exact ⟨n,r,hn,ha.trans hd.le,hk,hz.trans hh,.inr hh,by omega,
    (Nat.pow_le_pow_left (by omega : r ≤ 256) _).trans
      (Nat.le_mul_of_pos_right _ (by omega))⟩

theorem Spot.high16 (h : Spot T p k n r) (ht : 8^64 ≤ T) : 2^16 ≤ d n := by
  have hh : T ≤ T^20 := by simpa using Nat.pow_le_pow_right (show 0 < T by omega) (by decide : 1 ≤ 20)
  exact (show 2^16 ≤ T by omega).trans (hh.trans h.high)

theorem Spot.move (h : Spot T p k n r) (ht : 8^64 ≤ T) (e : Run s n L)
    (hl : L.length=64) (he : d n^2 < d s) : Spot T p k s (r+(n-s)) := by
  have hs := e.basics
  rw [hl] at hs
  have hu := h.high16 ht
  have hv : 2^16*d n ≤ d n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ hu
  have hh := h.high
  have hn := h.near
  have hf := h.eqn
  have hm := h.small
  refine ⟨by omega,by omega,h.one,by omega,.inr ((Nat.pow_le_pow_left hm 2).trans he.le),
    by omega,?_⟩
  have hi : r+(n-s) ≤ 2*max r 256 := by omega
  have hj : (max r 256)^16 ≤ 256^16*d n := by
    rcases le_total r 256 with h₁|h₁
    · rw [max_eq_right h₁]
      exact Nat.le_mul_of_pos_right _ (by omega)
    rw [max_eq_left h₁]; exact h.shift
  calc
    _ ≤ (2*max r 256)^16 := Nat.pow_le_pow_left hi _
    _ = 2^16*(max r 256)^16 := mul_pow _ _ _
    _ ≤ 2^16*(256^16*d n) := Nat.mul_le_mul_left _ hj
    _ ≤ _ := by omega

theorem Spot.select (h : Spot T p k n r) (ht : 8^64 ≤ T) :
    ∃ s m z L, Spot T p k m z ∧ Run s m L ∧ L.length = 64 ∧ d s ≤ d m^2 := by
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    have hu := h.high16 ht
    have hn : 0 < n := by
      by_contra! hf
      rw [Nat.eq_zero_of_le_zero hf] at hu
      exact (by decide : ¬2^16 ≤ d 0) hu
    have hh := Nat.le_of_dvd hn (div_n n)
    obtain ⟨s,L,e,hl⟩ := trace_back 64 (by omega : 4*64 < n) (by omega)
    rcases le_or_gt (d s) (d n^2) with he|he
    · exact ⟨s,n,r,L,h,e,hl,he⟩
    have hs : s < n := by
      have h₀ := e.basics.2.2.1
      by_contra! hf
      rw [show s=n by omega] at he
      have hv : d n ≤ d n^2 := by simpa using Nat.pow_le_pow_right (by omega : 0 < d n) (by decide : 1 ≤ 2)
      exact he.not_ge hv
    exact ih s hs (h.move ht e hl he)
end

section
-- Group the earliest multiplier G by t^16 <= G < (t+1)^16. The cubic estimate puts p above a
-- constant times t^32.
def scaleCost : ℕ := 8^64*2^16

theorem scale_pos : 0 < scaleCost := by unfold scaleCost; positivity

theorem shell {G T : ℕ} (hG : 0 < G) (hT : T^16 ≤ G) :
    ∃ t : ℕ, T ≤ t ∧ t^16 ≤ G ∧ G ≤ 2^16*t^16 ∧ 0 < t := by
  let t := Nat.findGreatest (fun x : ℕ => x^16 ≤ G) G
  have hm : t^16 ≤ G := Nat.findGreatest_spec (P := fun x : ℕ => x^16 ≤ G)
    ((Nat.le_self_pow (by decide) T).trans hT) hT
  have hg : ∀ k, t < k → G < k^16 := by
    intro k hk
    by_contra! h
    exact Nat.findGreatest_is_greatest hk ((Nat.le_self_pow (by decide) k).trans h) h
  have hl : T ≤ t := le_of_not_gt fun he => (hg _ he).not_ge hT
  have hp : 0 < t := by
    by_contra! he
    have hh := hg 1 (by omega)
    rw [one_pow] at hh
    omega
  refine ⟨t,hl,hm,?_,hp⟩
  rw [←mul_pow]
  exact (hg _ (show t < 2*t by omega)).le

variable {T p k n r s t : ℕ} {L : Word}

theorem Spot.first_scale (h : Spot T p k n r) (ht : 8^64 ≤ T)
    (e : Run s n L) (hl : L.length=64) : T^16 ≤ d s := by
  have hu := e.growth
  rw [hl] at hu
  have hh : 8^64 ≤ T^4 := ht.trans (Nat.le_self_pow (by decide) T)
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8^64)
  calc
    _ ≤ T^4*T^16 := Nat.mul_le_mul_right _ hh
    _ = T^20 := (pow_add T 4 16).symm
    _ ≤ _ := h.high.trans hu

theorem Spot.scale_bounds (h : Spot T p k n r)
    (e : Run s n L) (hl : L.length=64) (he : d s ≤ d n^2)
    (ht : 0 < t) (htl : t^16 ≤ d s) (htu : d s ≤ 2^16*t^16) :
    t^8 ≤ d n ∧ r ≤ (256*scaleCost)*t ∧
    (k = head (d s) L ∨ k ≤ scaleCost*t^8) ∧
    t^32 ≤ (4000000*scaleCost)*p := by
  have h₀ := e.growth
  rw [hl] at h₀
  have h₁ : d n ≤ scaleCost * t^16 := by
    unfold scaleCost
    rw [mul_assoc]
    exact h₀.trans (Nat.mul_le_mul_left _ htu)
  have h₂ := h.small
  have hw : scaleCost ≤ scaleCost^2 := Nat.le_self_pow (by decide) _
  have ha : 0 < s := e.basics.1
  have hh := e.basics.2.2.1
  have hz := h.eqn
  refine ⟨?_,?_,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [←pow_mul]
    exact htl.trans he
  · apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
    rw [mul_pow,mul_pow,mul_assoc]
    exact h.shift.trans (Nat.mul_le_mul_left _
      (h₁.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))))
  · rw [e.basics.2.2.2.2.2]
    refine h.type.imp_right fun hk => ?_
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow,←pow_mul]
    exact hk.trans (h₁.trans (Nat.mul_le_mul_right _ hw))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < t^16 by positivity)
  calc
    _ = (t^16)^3 := by rw [←pow_add,←pow_mul]
    _ ≤ d s^3 := Nat.pow_le_pow_left htl _
    _ ≤ 4000000*s := cube_d ha (above s)
    _ ≤ 4000000*(k*p) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 4000000*((scaleCost*t^16)*p) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (h₂.trans h₁))
    _ = _ := by ac_rfl
end

section
-- An elementary subpower bound on the divisor count, used with a fixed exponent.
open Real
theorem polynomial_power (R : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ a : ℕ, (a+1)^R ≤ C * 2^a := by
  obtain ⟨M,hM⟩ := (tendsto_pow_const_div_const_pow_of_one_lt R
    (show (1:ℝ) < 2 by norm_num)).bddAbove_range
  obtain ⟨C,hC⟩ := exists_nat_gt (max 1 (M*2))
  have h1 := lt_of_le_of_lt (le_max_left _ _) hC
  have h2 := lt_of_le_of_lt (le_max_right _ _) hC
  refine ⟨C,by exact_mod_cast h1.le,fun a => ?_⟩
  have h := hM (Set.mem_range_self (f := fun j : ℕ => (j:ℝ)^R / 2^j) (a+1))
  have ha := (div_le_iff₀ (by positivity : (0:ℝ) < 2^(a+1))).mp h
  have : ((a+1 : ℕ):ℝ)^R ≤ (C:ℝ)*2^a := by
    rw [pow_succ] at ha
    exact ha.trans (by nlinarith only [mul_le_mul_of_nonneg_right h2.le (by positivity : (0:ℝ) ≤ 2^a)])
  exact_mod_cast this

theorem prime_power (R C : ℕ) (h : ∀ a : ℕ, (a+1)^R ≤ C * 2^a) (a p : ℕ)
    (hp : 2 ≤ p) :
    (a+1)^R ≤ (if p < 2^R then C else 1) * p^a := by
  split
  · exact (h a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))
  rename_i hh
  rw [one_mul]
  have ha : a+1 ≤ 2^a := Nat.lt_pow_self (by decide)
  apply (Nat.pow_le_pow_left ha R).trans
  rw [← pow_mul,mul_comm,pow_mul]
  exact Nat.pow_le_pow_left (le_of_not_gt hh) _

theorem tau_power (R : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ N : ℕ, 0 < N → N.divisors.card ^ R ≤ A * N := by
  obtain ⟨C,hC,h⟩ := polynomial_power R
  refine ⟨C^(2^R),one_le_pow₀ hC,fun N hN => ?_⟩
  rw [Nat.card_divisors hN.ne', ← prod_pow]
  apply (prod_le_prod' fun p hp => prime_power R C h (N.factorization p) p
    (Nat.prime_of_mem_primeFactors hp).two_le).trans
  rw [prod_mul_distrib,← prod_filter,prod_const, ← Nat.prod_primeFactors_pow_factorization hN.ne']
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_right hC
  have he : (N.primeFactors.filter fun p => p < 2^R) ⊆ range (2^R) :=
    fun _ hp => mem_range.mpr (mem_filter.mp hp).2
  exact (card_le_card he).trans (card_range _).le
end

section
-- Each forward move chooses a gap and a divisor of a number linear in the preceding multiplier.
def degree (t : ℕ) := (Icc 1 (10*scaleCost*t^16)).sup (fun n => n.divisors.card)

theorem degree_bound : ∃ C : ℕ, ∀ t : ℕ, 0 < t → (3*degree t)^64 ≤ C*t := by
  obtain ⟨A,hA,h⟩ := tau_power (64*16)
  refine ⟨3^64*(A*(10*scaleCost)),fun t ht => ?_⟩
  have hs := scale_pos
  let D := A*(10*scaleCost)
  have hd : 0 < D := by unfold D; positivity
  have he : (Icc 1 (10*scaleCost*t^16)).Nonempty :=
    ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.mul_pos (Nat.mul_pos (by decide) hs) (by positivity)⟩⟩
  obtain ⟨n,hn,hh⟩ := exists_mem_eq_sup _ he (fun n => n.divisors.card)
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  unfold degree
  rw [hh,mul_pow,mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.pow_le_pow_iff_left (by decide : 16 ≠ 0)).mp
  rw [←pow_mul,mul_pow]
  have hu := (h n hn₁).trans (Nat.mul_le_mul_left A hn₂)
  rw [←mul_assoc] at hu
  exact hu.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))

def choices (g : ℕ) : Finset (ℕ × ℕ) :=
  ((g+2).divisors.image (fun x => (2,x)) ∪
   (3*g+3).divisors.image (fun x => (3,x))) ∪
   (6*g+4).divisors.image (fun x => (4,x))

theorem count_choices {g t : ℕ} (ht : 0 < t) (hg : g ≤ scaleCost*t^16) :
    (choices g).card ≤ 3*degree t := by
  have he := Nat.mul_pos scale_pos (show 0 < t^16 by positivity)
  have h (n j : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 6*g+4) :
      (n.divisors.image (fun x => (j,x))).card ≤ degree t := by
    apply card_image_le.trans
    exact le_sup (f := fun a : ℕ => a.divisors.card)
      (mem_Icc.mpr ⟨hn,by rw [mul_assoc]; omega⟩)
  unfold choices
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add_right (card_union_le _ _) _).trans
  have := h (g+2) 2 (by omega) (by omega)
  have := h (3*g+3) 3 (by omega) (by omega)
  have := h (6*g+4) 4 (by omega) (by omega)
  omega
end

section
variable {g m n j u s t l : ℕ} {L : Word}

theorem Link.choice (h : Link m n j u) : (j,d n) ∈ choices (d m) := by
  have hi := h.caps
  have hd := Nat.mem_divisors.mpr ⟨h.divisor,by omega⟩
  unfold choices
  rw [mem_union,mem_union]
  rcases h.kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [one_mul] at hd
    exact .inl (.inl (mem_image.mpr ⟨_,hd,rfl⟩))
  · exact .inl (.inr (mem_image.mpr ⟨_,hd,rfl⟩))
  exact .inr (mem_image.mpr ⟨_,hd,rfl⟩)

def extend (g t : ℕ) (L : Word) : Finset Word :=
  if head g L ≤ scaleCost*t^16 then (choices (head g L)).image fun a => a::L else ∅

def words (g t : ℕ) : ℕ → Finset Word
  | 0 => {[]}
  | l+1 => (words g t l).biUnion (extend g t)

theorem count_words (g l : ℕ) (ht : 0 < t) :
    (words g t l).card ≤ (3*degree t)^l := by
  induction l with
  | zero => simp [words]
  | succ l ih =>
    rw [words,pow_succ]
    refine (card_biUnion_le_card_mul _ _ _ ?_).trans (Nat.mul_le_mul_right _ ih)
    intro L _
    unfold extend
    split
    · exact card_image_le.trans (count_choices ht (by assumption))
    simp

theorem Run.mem_words (e : Run s n L) (hl : L.length ≤ 64) (hg : d s ≤ 2^16*t^16) :
    L ∈ words (d s) t L.length := by
  induction e with
  | nil => simp [words]
  | @add m n j u L h e ih =>
    rw [List.length_cons,words]
    rw [List.length_cons] at hl
    have he := e.basics.2.2.2.2.2
    have h₀ : d m ≤ scaleCost*t^16 := by
      unfold scaleCost
      rw [mul_assoc]
      exact e.growth.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) hg)
    refine mem_biUnion.mpr ⟨L,ih (by omega),?_⟩
    unfold extend
    rw [he,if_pos h₀]
    exact mem_image.mpr ⟨_,h.choice,rfl⟩
end

section
-- There are O(t^16) choices for G, O(t) for the whole word, O(t) offsets and O(t^8) multipliers
-- k, including the option that k is the last multiplier.
abbrev Record := ℕ × ℕ × Word

def tags (t g : ℕ) (L : Word) : Finset Record :=
  ((insert (head g L) (Icc 1 (scaleCost*t^8))) ×ˢ
    range ((256*scaleCost)*t+1)).image fun z => (z.1,z.2,L)

def table (t : ℕ) : Finset Record :=
  (Icc 1 (2^16*t^16)).biUnion fun g =>
    (words g t 64).biUnion (tags t g)

theorem count_tags {t : ℕ} (ht : 0 < t) (g : ℕ) (L : Word) :
    (tags t g L).card ≤ ((scaleCost+1)*t^8)*((256*scaleCost+1)*t) := by
  unfold tags
  refine card_image_le.trans ?_
  rw [card_product,card_range]
  apply Nat.mul_le_mul
  · apply (card_insert_le _ _).trans
    rw [Nat.card_Icc,add_mul,one_mul]
    have : 0 < t^8 := by positivity
    omega
  rw [add_mul]
  omega

theorem count_table : ∃ C : ℕ, ∀ t : ℕ, 0 < t → (table t).card ≤ C*t^26 := by
  obtain ⟨A,hA⟩ := degree_bound
  refine ⟨2^16*A*(scaleCost+1)*(256*scaleCost+1),fun t ht => ?_⟩
  have hw (g : ℕ) : (words g t 64).card ≤ A*t := (count_words _ _ ht).trans (hA _ ht)
  unfold table
  refine (card_biUnion_le_card_mul _ _ (A*t*(((scaleCost+1)*t^8)*((256*scaleCost+1)*t)))
      ?_).trans ?_
  · exact fun g _ => (card_biUnion_le_card_mul _ _ _ (fun L _ => count_tags ht g L)).trans
      (Nat.mul_le_mul_right _ (hw g))
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)
end

section
-- Every prime missed by the desired set belongs to a record in some band t >= T.
def bottom := 4000000*scaleCost

def occurs (t : ℕ) (z : Record) (p : ℕ) : Prop :=
  t^32 ≤ bottom*p ∧ ∃ s n, Run s n z.2.2 ∧ z.2.2.length=64 ∧
    n+z.2.1=z.1*p ∧ 0 < z.1 ∧ z.1 ≤ d n ∧ z.2.1 ≤ 256*d n ∧ t^8 ≤ d n

def modulus (M : ℕ) (z : Record) := extra M z.1 z.2.2

theorem occurs.congr {t p p' M : ℕ} {z : Record} (h : occurs t z p)
    (h' : occurs t z p') (hp : p ≡ p' [MOD M]) :
    p ≡ p' [MOD M*modulus M z] := by
  obtain ⟨_,s,n,e,_,he,_⟩ := h
  obtain ⟨_,s',n',e',_,he',_⟩ := h'
  exact align e e' he he' hp

theorem occurs.pos {t p : ℕ} {z : Record} (h : occurs t z p) (M : ℕ) :
    0 < modulus M z := by
  obtain ⟨_,s,n,e,_⟩ := h
  exact remnant_pos _ (e.period_pos _)

theorem large_modulus : ∃ C : ℕ, 0 < C ∧ ∀ {p U V t : ℕ} {z : Record},
    Class p U V → occurs t z p → t^120 ≤ C*modulus (U*V) z := by
  obtain ⟨C,hC,h⟩ := spread
  refine ⟨C,hC,?_⟩
  rintro p U V t z f ⟨_,s,n,e,hl,he,h₁,h₂,h₃,h₄⟩
  exact h f e hl he h₁ h₂ h₃ h₄

theorem cover {U V T p : ℕ} (ht : 8^64 ≤ T) (f : Context p U V (T^40))
    (hp : p.Prime) (hs : ¬InSeq p) : ∃ t ≥ T, ∃ z ∈ table t, occurs t z p := by
  have h : ¬∀ k : ℕ, 1 < k → b (k*p) ≠ p := fun e => hs ⟨hp,e⟩
  push Not at h
  obtain ⟨k,hk,h⟩ := h
  obtain ⟨n,r,H⟩ := begin_at f hk h
  obtain ⟨s,n,r,L,J,e,hl,he⟩ := H.select ht
  obtain ⟨t,hT,h₁,h₂,h₃⟩ := shell (by have := e.basics; omega)
    (J.first_scale ht e hl)
  obtain ⟨ha,hb,hc,hd⟩ := J.scale_bounds e hl he h₃ h₁ h₂
  refine ⟨t,hT,(k,r,L),?_,hd,s,n,e,hl,J.eqn,by exact Nat.zero_lt_of_lt hk,J.small,J.near,ha⟩
  have hw := e.mem_words hl.le h₂
  rw [hl] at hw
  rw [table,mem_biUnion]
  refine ⟨d s,mem_Icc.mpr ⟨by have := e.basics; omega,h₂⟩,?_⟩
  rw [mem_biUnion]
  generalize words (d s) t 64 = w at hw ⊢
  refine ⟨L,hw,?_⟩
  rw [tags,mem_image]
  refine ⟨(k,r),mem_product.mpr ⟨?_,mem_range.mpr (Nat.lt_succ_of_le hb)⟩,rfl⟩
  exact mem_insert.mpr (hc.imp_right fun h₀ => mem_Icc.mpr ⟨by omega,h₀⟩)
end

section
-- The base modulus is the square of (10*T^40) factorial. Its logarithm is at most 200*T^80.
def base (T : ℕ) := (10*T^40).factorial^2

theorem base_pos (T : ℕ) : 0 < base T := pow_pos (Nat.factorial_pos _) _

theorem Class.base_coprime {a U V : ℕ} (f : Class a U V) : a.Coprime (U*V) := by
  apply Nat.Coprime.mul_right
  · show a.gcd U = 1
    rw [gcd_flip f.left]
    exact f.odd.symm
  show a.gcd V = 1
  rw [gcd_flip f.right]
  obtain ⟨e,he⟩ := f.pow
  rw [he]
  exact Nat.Coprime.pow_right _ (show Nat.Coprime 13 2 by decide)

theorem base_exists (T : ℕ) : ∃ a U V, Class a U V ∧ U*V=base T := by
  obtain ⟨e,U,h₁,h₂⟩ := Nat.exists_eq_two_pow_mul_odd (base_pos T).ne'
  let V := 2^e
  have hv : 0 < V := by unfold V; positivity
  have hu : 0 < U := Nat.pos_of_dvd_of_pos (show U ∣ base T from ⟨2^e,by rw [h₂,mul_comm]⟩)
    (base_pos T)
  have ho := Nat.coprime_two_right.mpr h₁
  obtain ⟨a,h₃,h₄⟩ := Nat.chineseRemainder (ho.pow_right e) (2*U-2) (13*V-13)
  refine ⟨a,U,V,⟨ho,⟨e,rfl⟩,?_,?_⟩,by rw [h₂,mul_comm]⟩
  · have h := h₃.add_right 2
    rw [Nat.sub_add_cancel (by omega)] at h
    exact (h.dvd_iff dvd_rfl).mpr (dvd_mul_left _ _)
  have h := h₄.add_right 13
  rw [Nat.sub_add_cancel (by omega)] at h
  exact (h.dvd_iff dvd_rfl).mpr (dvd_mul_left _ _)

theorem Class.shift {a U V p : ℕ} (f : Class a U V) (h : p ≡ a [MOD U*V]) :
    Class p U V := by
  refine ⟨f.odd,f.pow,?_,?_⟩
  · have he := (h.of_dvd (dvd_mul_right _ _)).add_right 2
    exact (he.dvd_iff dvd_rfl).mpr f.left
  have he := (h.of_dvd (dvd_mul_left _ _)).add_right 13
  exact (he.dvd_iff dvd_rfl).mpr f.right

theorem Class.context {a U V p T : ℕ} (f : Class a U V) (he : U*V=base T)
    (ht : 0 < T) (h : p ≡ a [MOD U*V]) (hp : 6*T^40+300 < p) :
    Context p U V (T^40) := by
  refine ⟨f.shift h,one_le_pow₀ ht,hp,?_⟩
  intro i j hi hj hi' hj'
  rw [he,base,sq]
  exact Nat.mul_dvd_mul (Nat.dvd_factorial hi hi') (Nat.dvd_factorial hj hj')

open Real

theorem base_log {T : ℕ} (ht : 0 < T) : log (base T) ≤ 200*(T:ℝ)^80 := by
  let n := 10*T^40
  have hn : 0 < n := by unfold n; positivity
  have h : log (n.factorial:ℝ) ≤ (n:ℝ)*n := calc
    _ ≤ log ((n:ℝ)^n) := Real.log_le_log
      (by exact_mod_cast Nat.factorial_pos n) (by exact_mod_cast Nat.factorial_le_pow n)
    _ = (n:ℝ)*log n := log_pow _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (log_le_self (by positivity)) (by positivity)
  change log ((n.factorial^2 : ℕ):ℝ) ≤ _
  rw [Nat.cast_pow,log_pow]
  push_cast
  apply (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
  unfold n
  push_cast
  exact le_of_eq (by ring)
end

section
-- Use logarithmic prime weights near s = 1. No prime number theorem with varying modulus is
-- assumed.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def wt (s : ℝ) (n : ℕ) := 1/(n:ℝ)^s
def pm (s : ℝ) (n : ℕ) := vonMangoldt n * wt s n
def lw (s : ℝ) (n : ℕ) := Real.log n * wt s n
def Z (s : ℝ) := ∑' n, wt s n
def Mang (s : ℝ) := ∑' n, pm s n

variable {s : ℝ} {n m : ℕ}

theorem wt_nonneg (s : ℝ) (n : ℕ) : 0 ≤ wt s n := by unfold wt; positivity
theorem pm_nonneg (s : ℝ) (n : ℕ) : 0 ≤ pm s n :=
  mul_nonneg vonMangoldt_nonneg (wt_nonneg s n)
theorem lw_nonneg (s : ℝ) (n : ℕ) : 0 ≤ lw s n :=
  mul_nonneg (log_natCast_nonneg n) (wt_nonneg s n)
theorem Z_nonneg (s : ℝ) : 0 ≤ Z s := tsum_nonneg (wt_nonneg s)
theorem Mang_nonneg (s : ℝ) : 0 ≤ Mang s := tsum_nonneg (pm_nonneg s)
theorem wt_one (s : ℝ) : wt s 1 = 1 := by simp [wt]
theorem wt_zero (hs : 1 < s) : wt s 0 = 0 := by
  simp [wt,Real.zero_rpow (show s ≠ 0 by linarith)]
theorem wt_mul (s : ℝ) (m n : ℕ) : wt s (m*n) = wt s m*wt s n := by
  rw [wt,wt,wt,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem wt_le (hs : 1 < s) (hn : 0 < n) : wt s n ≤ 1/(n:ℝ) := by
  apply one_div_le_one_div_of_le (by positivity)
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact Real.self_le_rpow_of_one_le h hs.le

theorem wt_anti (hs : 1 < s) (hm : 0 < m) (h : m ≤ n) : wt s n ≤ wt s m := by
  apply one_div_le_one_div_of_le (by positivity)
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast h) (by linarith)

theorem wt_sum (hs : 1 < s) : Summable (wt s) :=
  Real.summable_one_div_nat_rpow.mpr hs

theorem rc_sum {q : ℕ} (a : ZMod q) (hs : 1 < s) :
    Summable fun n => residueClass a n / (n:ℝ)^s :=
  LSeries.summable_real_of_abscissaOfAbsConv_lt
    ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hs))

theorem pm_sum (hs : 1 < s) : Summable (pm s) := by
  refine (rc_sum (1 : ZMod 1) hs).congr fun n => ?_
  rw [pm,wt,←mul_div_assoc,mul_one]
  unfold residueClass
  rw [Set.indicator_of_mem (show n ∈ {k : ℕ | (k : ZMod 1) = 1} from Subsingleton.elim _ _)]

end
end

section
-- The residue at one for a fixed reduced progression, from the Mathlib Dirichlet L-series
-- results.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem class_series {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {s : ℝ} (hs : 1 < s) :
    (s-1)*(∑' n, residueClass a n / (n:ℝ)^s) =
       (s-1)*(LFunctionResidueClassAux a s).re + (q.totient:ℝ)⁻¹ := by
  have he : (LFunctionResidueClassAux a s).re =
      (∑' n, residueClass a n / (n:ℝ)^s) - (q.totient:ℝ)⁻¹/(s-1) := by
    have h₀ : (s:ℂ) ∈ {z : ℂ | 1 < z.re} := hs
    have h₁ : LSeries (fun n => (residueClass a n:ℂ)) s =
        ((∑' n, residueClass a n / (n:ℝ)^s : ℝ):ℂ) := by
      rw [LSeries, Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      rw [LSeries.term_of_ne_zero hn, Complex.ofReal_div,Complex.ofReal_cpow
        (Nat.cast_nonneg n)]
      simp
    rw [eqOn_LFunctionResidueClassAux ha h₀]
    simp only [h₁]
    have hj : (↑q.totient : ℂ)⁻¹ / ((s:ℂ)-1) =
        (((q.totient:ℝ)⁻¹/(s-1):ℝ):ℂ) := by push_cast; rfl
    rw [hj,Complex.sub_re]
    rfl
  rw [he]
  have h : s-1 ≠ 0 := by linarith
  field_simp
  ring

theorem class_limit {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun s : ℝ => (s-1)*(∑' n, residueClass a n / (n:ℝ)^s))
      (𝓝[>] 1) (𝓝 (q.totient:ℝ)⁻¹) := by
  have hc : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[{z : ℂ | 1 ≤ z.re}] 1) := by
    rw [← Complex.ofReal_one]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hs => show (1:ℝ) ≤ _ from le_of_lt hs)
  have hx := (continuousOn_LFunctionResidueClassAux a) 1
    (show (1:ℂ) ∈ {z : ℂ | 1 ≤ z.re} from by simp)
  have hu : Tendsto (fun s : ℝ => (LFunctionResidueClassAux a s).re)
      (𝓝[>] 1) (𝓝 (LFunctionResidueClassAux a 1).re) :=
    Complex.continuous_re.continuousAt.tendsto.comp (hx.tendsto.comp hc)
  have hd : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 (1-1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub tendsto_const_nhds)
    simpa only [sub_self] using h
  have hw := (hd.mul hu).add_const (q.totient:ℝ)⁻¹
  rw [zero_mul,zero_add] at hw
  apply hw.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (class_series ha hs).symm

theorem near_bounds : ∀ᶠ s : ℝ in 𝓝[>] 1,
    1 < s ∧ s ≤ 2 ∧ (s-1)*Z s ≤ 2 ∧ (s-1)*Mang s ≤ 2 := by
  have hm : Tendsto (fun s : ℝ => (s-1)*Mang s) (𝓝[>] 1) (𝓝 1) := by
    have he := class_limit (isUnit_one : IsUnit (1 : ZMod 1))
    simp only [Nat.totient_one,Nat.cast_one,inv_one] at he
    apply he.congr'
    filter_upwards with s
    refine congrArg (fun x => (s-1)*x) (tsum_congr fun n => ?_)
    rw [pm,wt,←mul_div_assoc,mul_one]
    unfold residueClass
    rw [Set.indicator_of_mem (show n ∈ {k : ℕ | (k : ZMod 1) = 1} from Subsingleton.elim _ _)]
  filter_upwards [self_mem_nhdsWithin, Ioc_mem_nhdsGT (by norm_num : (1:ℝ)<2),
    tendsto_sub_mul_tsum_nat_rpow.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    hm.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2))]
    with s h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂.2,h₃.le,h₄.le⟩

end
end

section
-- Prime powers other than primes and an arbitrary finite initial segment make a bounded
-- contribution.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def lost {Q : ℕ} (a : ZMod Q) (N n : ℕ) : ℝ :=
  (if n.Prime then 0 else residueClass a n)/(n:ℝ) +
  (if n ≤ N then residueClass a n/(n:ℝ) else 0)

theorem lost_sum {Q : ℕ} (a : ZMod Q) (N : ℕ) : Summable (lost a N) := by
  unfold lost
  apply (summable_residueClass_non_primes_div a).add
  exact summable_of_ne_finset_zero (s := range (N+1)) (fun n hn => by
    rw [mem_range] at hn
    simp [show ¬n ≤ N by omega])

theorem lost_nonneg {Q : ℕ} (a : ZMod Q) (N n : ℕ) : 0 ≤ lost a N n := by
  have := residueClass_nonneg a n
  unfold lost
  split_ifs <;> positivity

theorem keep_estimate {s : ℝ} (hs : 1 < s) (a Q N n : ℕ) :
    residueClass (a : ZMod Q) n / (n:ℝ)^s ≤
      (if N < n ∧ n.Prime ∧ n ≡ a [MOD Q] then pm s n else 0) +
      lost (a : ZMod Q) N n := by
  by_cases h : N < n ∧ n.Prime ∧ n ≡ a [MOD Q]
  · rw [if_pos h,pm,wt,←mul_div_assoc,mul_one]
    refine le_add_of_le_of_nonneg ?_ (lost_nonneg _ _ _)
    exact div_le_div_of_nonneg_right (residueClass_le _ _) (by positivity)
  rw [if_neg h,zero_add]
  by_cases hp : n ≡ a [MOD Q]
  · have hu : residueClass (a : ZMod Q) n / (n:ℝ)^s ≤
        residueClass (a : ZMod Q) n / (n:ℝ) := by
      rcases eq_zero_or_pos n with rfl|hn
      · simp
      exact div_le_div_of_nonneg_left (residueClass_nonneg _ _) (by positivity)
        (Real.self_le_rpow_of_one_le (by exact_mod_cast hn) hs.le)
    have hh : n ≤ N ∨ ¬n.Prime := by by_contra! hh; exact h ⟨hh.1,hh.2,hp⟩
    apply hu.trans
    have hn := residueClass_nonneg (a : ZMod Q) n
    unfold lost
    rcases hh with h₁ | h₁
    · rw [if_pos h₁]
      exact le_add_of_nonneg_left (by split <;> positivity)
    rw [if_neg h₁]
    exact le_add_of_nonneg_right (by split <;> positivity)
  have he : residueClass (a : ZMod Q) n = 0 := Set.indicator_of_notMem
    (show n ∉ {k : ℕ | (k : ZMod Q) = a} from
      fun hn => hp ((ZMod.natCast_eq_natCast_iff _ _ _).mp hn)) _
  rw [he,zero_div]
  exact lost_nonneg _ _ _

theorem plentiful {Q a : ℕ} (hq : 0 < Q) (ha : a.Coprime Q) (N : ℕ) :
    ∀ᶠ s : ℝ in 𝓝[>] 1, ∃ S : Finset ℕ,
      (∀ n ∈ S, N < n ∧ n.Prime ∧ n ≡ a [MOD Q]) ∧
      (2*(Q:ℝ))⁻¹ / (s-1) < ∑ n ∈ S, pm s n := by
  let : NeZero Q := ⟨hq.ne'⟩
  let b : ZMod Q := a
  let E := ∑' n, lost b N n
  have hd : Tendsto (fun s : ℝ => (s-1)*E) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 (1-1)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.sub tendsto_const_nhds)
    simpa only [sub_self,zero_mul] using h.mul_const E
  have hl := (class_limit (show IsUnit b from (ZMod.isUnit_iff_coprime _ _).mpr ha)).sub hd
  rw [sub_zero] at hl
  have ht : (2*(Q:ℝ))⁻¹ < (Q.totient:ℝ)⁻¹ := by
    have hu := Nat.totient_pos.mpr hq
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (by exact_mod_cast (show Q.totient < 2*Q by have := Nat.totient_le Q; omega))
  filter_upwards [self_mem_nhdsWithin, hl.eventually (lt_mem_nhds ht)] with s hs h₀
  have hs' : 1 < s := hs
  have hc : (2*(Q:ℝ))⁻¹ / (s-1) + E < ∑' n, residueClass b n / (n:ℝ)^s := by
    rw [← lt_sub_iff_add_lt,div_lt_iff₀ (by linarith : 0 < s-1),mul_comm _ (s-1), mul_sub (s-1)]
    exact h₀
  by_contra! hn
  apply hc.not_ge
  refine Real.tsum_le_of_sum_le (fun n => div_nonneg (residueClass_nonneg _ _)
    (by positivity)) ?_
  intro S
  have hu := hn (S.filter fun n => N < n ∧ n.Prime ∧ n ≡ a [MOD Q])
    (fun _ h => (mem_filter.mp h).2)
  rw [sum_filter] at hu
  refine (sum_le_sum fun n _ => keep_estimate hs' a Q N n).trans ?_
  rw [sum_add_distrib]
  exact add_le_add hu ((lost_sum b N).sum_le_tsum S (fun n _ => lost_nonneg _ _ n))

end
end

section
-- For a finite set of integers, decompose the logarithm as the sum of von Mangoldt over
-- divisors. A pair (d,m) contributes to d*m.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def pairWt (s : ℝ) (u : ℕ × ℕ) := pm s u.1 * wt s u.2

def cells (S : Finset ℕ) := S.biUnion Nat.divisorsAntidiagonal

theorem decompose (S : Finset ℕ) (s : ℝ) :
    ∑ n ∈ S, lw s n = ∑ u ∈ cells S, pairWt s u := by
  have hd : (S : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ m _ h
    exact disjoint_left.mpr fun u hn hm =>
      h ((Nat.mem_divisorsAntidiagonal.mp hn).1.symm.trans
        (Nat.mem_divisorsAntidiagonal.mp hm).1)
  rw [cells,sum_biUnion hd]
  refine sum_congr rfl (fun n _ => ?_)
  unfold pairWt
  rw [Nat.sum_divisorsAntidiagonal (fun a b => pm s a * wt s b)]
  rw [lw,←vonMangoldt_sum,sum_mul]
  refine sum_congr rfl (fun d hd => ?_)
  rw [pm,mul_assoc,←wt_mul, Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1]

theorem pairWt_nonneg (s : ℝ) (u : ℕ × ℕ) : 0 ≤ pairWt s u :=
  mul_nonneg (pm_nonneg _ _) (wt_nonneg _ _)

theorem packed (s : ℝ) (P : Finset (ℕ × ℕ)) (S : Finset ℕ)
    (h : ∀ u ∈ P, u.1*u.2 ∈ S ∧ u.1*u.2 ≠ 0) :
    ∑ u ∈ P, pairWt s u ≤ ∑ n ∈ S, lw s n := by
  rw [decompose]
  apply sum_le_sum_of_subset_of_nonneg _ (fun u _ _ => pairWt_nonneg s u)
  intro u hu
  exact mem_biUnion.mpr ⟨_,(h u hu).1,Nat.mem_divisorsAntidiagonal.mpr
    ⟨rfl,(h u hu).2⟩⟩

theorem log_total (S : Finset ℕ) {s : ℝ} (hs : 1 < s) :
    ∑ n ∈ S, lw s n ≤ Mang s * Z s := by
  rw [decompose]
  let P := cells S
  have hi : P ⊆ P.image Prod.fst ×ˢ P.image Prod.snd := by
    intro u hu
    exact mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hu⟩
  apply (sum_le_sum_of_subset_of_nonneg hi (fun u _ _ => pairWt_nonneg s u)).trans
  rw [sum_product]
  change ∑ d ∈ P.image Prod.fst, ∑ m ∈ P.image Prod.snd, pm s d*wt s m ≤ _
  rw [←sum_mul_sum]
  exact mul_le_mul ((pm_sum hs).sum_le_tsum _ fun n _ => pm_nonneg s n)
    ((wt_sum hs).sum_le_tsum _ fun n _ => wt_nonneg s n)
    (sum_nonneg fun n _ => wt_nonneg s n) (Mang_nonneg s)

end
end

section
-- A progression contains at most one integer per block [j*Q,(j+1)*Q). This bounds its
-- logarithmic sum from above.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
variable {s : ℝ} {n Q a : ℕ}

theorem log_block (hs : 1 < s) (hq : 0 < Q) (hn : Q ≤ n) :
    lw s n ≤ wt s Q * (Real.log (2*Q:ℝ)*wt s (n/Q)+lw s (n/Q)) := by
  let j := n/Q
  have hj : 1 ≤ j := Nat.div_pos hn hq
  have he : n < (j+1)*Q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have hx : n ≤ 2*Q*j := calc
    _ ≤ (j+1)*Q := he.le
    _ ≤ (2*j)*Q := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ac_rfl
  have hp := hq.trans_le hn
  have hu : Real.log n ≤ Real.log (2*Q:ℝ)+Real.log j := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hx)
  have hw : wt s n ≤ wt s Q * wt s j := by
    rw [←wt_mul,mul_comm]
    exact wt_anti hs (Nat.mul_pos hj hq) (Nat.div_mul_le_self n Q)
  calc
    _ ≤ (Real.log (2*Q:ℝ)+Real.log j) * (wt s Q*wt s j) :=
      mul_le_mul hu hw (wt_nonneg _ _) ((log_natCast_nonneg _).trans hu)
    _ = _ := by unfold lw; unfold j; ring

theorem log_progression (hs : 1 < s) (hq : 0 < Q)
    (S : Finset ℕ) (ha : ∀ n ∈ S, Q ≤ n ∧ n ≡ a [MOD Q]) :
    ∑ n ∈ S, lw s n ≤ wt s Q * ((Real.log (2*Q:ℝ)+Mang s)*Z s) := by
  have hinj : Set.InjOn (fun n => n/Q) (S : Set ℕ) := by
    intro x hx y hy he
    have hv : x%Q=y%Q := (ha x hx).2.trans (ha y hy).2.symm
    calc
      _ = Q*(x/Q)+x%Q := (Nat.div_add_mod _ _).symm
      _ = _ := by rw [show x/Q=y/Q from he,hv,Nat.div_add_mod]
  have hlog : 0 ≤ Real.log (2*Q:ℝ) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ 2*Q by omega))
  apply (sum_le_sum (fun n hn => log_block hs hq (ha n hn).1)).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,add_mul _ (Mang s)]
  apply mul_le_mul_of_nonneg_left _ (wt_nonneg _ _)
  have h₁ := (wt_sum hs).sum_le_tsum (S.image fun n => n/Q) (fun n _ => wt_nonneg s n)
  have h₂ := log_total (S.image fun n => n/Q) hs
  rw [sum_image hinj] at h₁ h₂
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hlog) h₂

end
end

section
-- For each d coprime to Q, choose a factor m in each block such that d*m is in the prescribed
-- progression.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem residue_exists {Q d : ℕ} (hq : 0 < Q) (hd : d.Coprime Q) (a : ℕ) :
    ∃ w : ℕ, w < Q ∧ d*w ≡ a [MOD Q] := by
  obtain ⟨z,hz,h⟩ := Nat.chineseRemainder hd 0 a
  obtain ⟨u,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz
  exact ⟨u%Q,Nat.mod_lt _ hq,((Nat.mod_modEq _ _).mul_left d).trans h⟩

def unitResidue (Q a d : ℕ) : ℕ :=
  if h : 0 < Q ∧ d.Coprime Q then (residue_exists h.1 h.2 a).choose else 0

def slot (Q a d j : ℕ) := (j+1)*Q + unitResidue Q a d

theorem slot_facts {Q d : ℕ} (hq : 0 < Q) (hd : d.Coprime Q) (a j : ℕ) :
    Q ≤ slot Q a d j ∧ slot Q a d j ≤ Q*(j+2) ∧ d*slot Q a d j ≡ a [MOD Q] := by
  have h₁ : unitResidue Q a d < Q ∧ d * unitResidue Q a d ≡ a [MOD Q] := by
    rw [unitResidue,dif_pos (And.intro hq hd)]
    exact (residue_exists hq hd a).choose_spec
  unfold slot
  refine ⟨?_,?_,?_⟩
  · rw [add_mul,one_mul]
    omega
  · rw [mul_add Q, mul_comm j.succ Q]
    rw [Nat.succ_eq_add_one,mul_add Q,mul_one]
    omega
  rw [mul_add,←mul_assoc]
  exact (Nat.ModEq.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left Q (d*(j+1))))
    h₁.2).trans (by rw [zero_add])

def tile (Q a : ℕ) (u : ℕ × ℕ) := (u.1,slot Q a u.1 u.2)

theorem tile_inj {Q : ℕ} (hq : 0 < Q) (a : ℕ) : Function.Injective (tile Q a) := by
  rintro ⟨d,j⟩ ⟨d',j'⟩ he
  simp only [tile,slot,Prod.mk.injEq] at he
  obtain ⟨rfl,he⟩ := he
  have := Nat.eq_of_mul_eq_mul_right hq (Nat.add_right_cancel he)
  exact Prod.ext rfl (Nat.add_right_cancel this)

end
end

section
-- Count the pairs just constructed alongside (p,1). Their second coordinates keep the two
-- families disjoint.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def loadPairs (Q a : ℕ) (S D J : Finset ℕ) :=
  S.image (fun x => (x,1)) ∪ (D ×ˢ J).image (tile Q a)

variable {Q a : ℕ} {s : ℝ} {S D J : Finset ℕ}

theorem load_lower (hs : 1 < s) (hq : 1 < Q)
    (hD : ∀ n ∈ D, n.Coprime Q) (a : ℕ) (S J : Finset ℕ) :
    (∑ n ∈ S, pm s n) + wt s Q*((∑ n ∈ D, pm s n)* ∑ j ∈ J, wt s (j+2)) ≤
      ∑ u ∈ loadPairs Q a S D J, pairWt s u := by
  have hu : Disjoint (S.image (fun x => (x,1))) ((D ×ˢ J).image (tile Q a)) := by
    rw [disjoint_left]
    intro x hx hy
    obtain ⟨n,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨d,j⟩,hd,he⟩ := mem_image.mp hy
    have hh : slot Q a d j = 1 := congrArg Prod.snd he
    have := (slot_facts (by omega) (hD d (mem_product.mp hd).1) a j).1
    omega
  rw [loadPairs,sum_union hu,sum_image (show Set.InjOn (fun x : ℕ => (x,(1:ℕ))) (S : Set ℕ)
    from fun _ _ _ _ h => congrArg Prod.fst h),sum_image (tile_inj (by omega : 0<Q) a).injOn]
  apply add_le_add
  · exact le_of_eq (by simp [pairWt,wt_one])
  rw [sum_mul_sum,mul_sum,sum_product]
  refine sum_le_sum fun d hd => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  have hb := slot_facts (by omega) (hD d hd) a j
  have hw := wt_anti hs (by omega : 0 < slot Q a d j) hb.2.1
  rw [wt_mul] at hw
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hw (pm_nonneg s d)

theorem load_facts (hq : 1 < Q)
    (hS : ∀ n ∈ S, Q < n ∧ n ≡ a [MOD Q])
    (hD : ∀ n ∈ D, 0 < n ∧ n.Coprime Q) {u : ℕ × ℕ} (hu : u ∈ loadPairs Q a S D J) :
    Q ≤ u.1*u.2 ∧ u.1*u.2 ≡ a [MOD Q] := by
  rcases mem_union.mp hu with h|h
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    simp only [mul_one]
    exact ⟨(hS p hp).1.le,(hS p hp).2⟩
  obtain ⟨⟨d,j⟩,hd,rfl⟩ := mem_image.mp h
  obtain ⟨hp,hc⟩ := hD d (mem_product.mp hd).1
  obtain ⟨hx,_,hy⟩ := slot_facts (by omega) hc a j
  exact ⟨hx.trans (Nat.le_mul_of_pos_left _ hp),hy⟩

theorem fill (hs : 1 < s) (hq : 1 < Q)
    (hS : ∀ n ∈ S, Q < n ∧ n ≡ a [MOD Q])
    (hD : ∀ n ∈ D, 0 < n ∧ n.Coprime Q) (J : Finset ℕ) :
    (∑ n ∈ S, pm s n) + wt s Q*((∑ n ∈ D, pm s n)* ∑ j ∈ J, wt s (j+2)) ≤
      wt s Q*((Real.log (2*Q:ℝ)+Mang s)*Z s) := by
  let P := loadPairs Q a S D J
  let X := P.image fun u => u.1*u.2
  refine (load_lower hs hq (fun n hn => (hD n hn).2) a S J).trans ?_
  apply (packed s P X ?_).trans (log_progression (a := a) hs (by omega) X ?_)
  · intro u hu
    exact ⟨mem_image_of_mem _ hu, (lt_of_lt_of_le (by omega : 0 < Q)
      (load_facts hq hS hD hu).1).ne'⟩
  intro n hn
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hn
  exact load_facts hq hS hD hu

end
end

section
-- The contribution of nonunits is at most 2*log Q. A prime power of exponent i with base
-- dividing Q divides Q^i and is at least 2^i.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem sum_cover {ι κ : Type*} [DecidableEq ι] (S : Finset ι) (I : Finset κ)
    (F : κ → Finset ι) (w : ι → ℝ) (hw : ∀ a, 0 ≤ w a)
    (h : ∀ a ∈ S, w a ≠ 0 → ∃ i ∈ I, a ∈ F i) :
    ∑ a ∈ S, w a ≤ ∑ i ∈ I, ∑ a ∈ F i, w a := by
  have hn (a : ι) (i : κ) : 0 ≤ if a ∈ F i then w a else 0 := by
    split
    · exact hw _
    exact le_rfl
  calc
    _ ≤ ∑ a ∈ S, ∑ i ∈ I, if a ∈ F i then w a else 0 := by
      refine sum_le_sum fun a ha => ?_
      by_cases hz : w a = 0
      · exact hz.le.trans (sum_nonneg fun i _ => hn _ i)
      obtain ⟨i,hi,he⟩ := h a ha hz
      have hu := single_le_sum (s := I) (f := fun j => if a ∈ F j then w a else 0)
        (fun j _ => hn a j) hi
      rwa [if_pos he] at hu
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      rw [←sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun a ha => (mem_filter.mp ha).2)
        (fun _ _ _ => hw _)

def layer (Q i : ℕ) := (Q^i).divisors.filter (fun d => 2^i ≤ d)

theorem in_layer {s : ℝ} {Q d : ℕ} (hq : 0 < Q) (hc : ¬d.Coprime Q)
    (hd : pm s d ≠ 0) : ∃ i < d, d ∈ layer Q i := by
  have hv := vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul hd)
  obtain ⟨p,i,hp,_,rfl⟩ := (isPrimePow_nat_iff d).mp hv
  have he : p ∣ Q := by
    by_contra hn
    exact hc ((hp.coprime_iff_not_dvd.mpr hn).pow_left i)
  have hl := Nat.pow_le_pow_left hp.two_le i
  refine ⟨i,(Nat.lt_pow_self (by decide : 1 < 2)).trans_le hl,?_⟩
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨pow_dvd_pow_of_dvd he _,by positivity⟩,hl⟩

theorem layer_mass {s : ℝ} (hs : 1 < s) (Q i : ℕ) :
    ∑ n ∈ layer Q i, pm s n ≤ (i:ℝ)*(1/2)^i * Real.log Q := by
  calc
    _ ≤ ∑ n ∈ layer Q i, vonMangoldt n * (1/2)^i := by
      refine sum_le_sum fun n hn => mul_le_mul_of_nonneg_left ?_ vonMangoldt_nonneg
      have he := (mem_filter.mp hn).2
      have hn' := lt_of_lt_of_le (by positivity : 0 < 2^i) he
      apply (wt_le hs hn').trans
      rw [div_pow,one_pow]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he)
    _ = (∑ n ∈ layer Q i, vonMangoldt n) * (1/2)^i := (sum_mul _ _ _).symm
    _ ≤ (∑ n ∈ (Q^i).divisors, vonMangoldt n) * (1/2)^i :=
      mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => vonMangoldt_nonneg)) (by positivity)
    _ = _ := by rw [vonMangoldt_sum,Nat.cast_pow,Real.log_pow]; ring

theorem nonunits {s : ℝ} (hs : 1 < s) {Q : ℕ} (hq : 0 < Q) (N : ℕ) :
    ∑ n ∈ range N with ¬n.Coprime Q, pm s n ≤ 2 * Real.log Q := by
  have hw : HasSum (fun i : ℕ => (i:ℝ)*(1/2)^i) 2 := by
    convert hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1/2:ℝ)‖ < 1) using 1
    · rfl
    norm_num
  apply (sum_cover _ (range N) (layer Q) (pm s) (pm_nonneg s) ?_).trans
  · apply (sum_le_sum (fun i _ => layer_mass hs Q i)).trans
    rw [←sum_mul]
    exact mul_le_mul_of_nonneg_right ((hw.summable.sum_le_tsum _ (fun _ _ =>
      by positivity)).trans_eq hw.tsum_eq) (Real.log_natCast_nonneg Q)
  intro n hn h
  obtain ⟨hl,he⟩ := mem_filter.mp hn
  obtain ⟨i,hi,h₀⟩ := in_layer hq he h
  exact ⟨i,mem_range.mpr (hi.trans (mem_range.mp hl)),h₀⟩

end
end

section
-- Passing to the limit cancels the product of two singular sums. This gives a uniform bound for
-- all moduli simultaneously.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
variable {s : ℝ} {Q a : ℕ} {S : Finset ℕ}

theorem load_limit (hs : 1 < s) (hq : 1 < Q)
    (hS : ∀ n ∈ S, Q < n ∧ n ≡ a [MOD Q]) :
    (∑ n ∈ S, pm s n) + wt s Q *
      ((Mang s-2*Real.log Q)*(Z s-1)) ≤
    wt s Q*((Real.log (2*Q:ℝ)+Mang s)*Z s) := by
  have hZ : HasSum (fun j : ℕ => wt s (j+2)) (Z s-1) := by
    rw [hasSum_nat_add_iff 2,show ∑ i ∈ range 2, wt s i = 1 by
      rw [sum_range_succ,sum_range_one,wt_zero hs,wt_one,zero_add],sub_add_cancel]
    exact (wt_sum hs).hasSum
  have hM : HasSum (pm s) (Mang s) := (pm_sum hs).hasSum
  have h := (((hM.tendsto_sum_nat.sub_const (2*Real.log Q)).mul
    hZ.tendsto_sum_nat).const_mul (wt s Q)).const_add (∑ n ∈ S, pm s n)
  refine le_of_tendsto h (Eventually.of_forall fun N => ?_)
  let D := (range N).filter (fun n : ℕ => n.Coprime Q)
  have hl : ∑ n ∈ range N, pm s n - 2*Real.log Q ≤ ∑ n ∈ D, pm s n := by
    have hne := nonunits hs (by omega : 0 < Q) N
    have he := sum_filter_add_sum_filter_not (range N) (fun n => n.Coprime Q) (pm s)
    unfold D
    linarith
  have hd : ∀ d ∈ D, 0 < d ∧ d.Coprime Q := by
    intro d hd
    have hc := (mem_filter.mp hd).2
    refine ⟨?_,hc⟩
    by_contra! h₀
    rw [Nat.eq_zero_of_le_zero h₀,Nat.coprime_zero_left] at hc
    omega
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hl (sum_nonneg fun j _ => wt_nonneg s (j+2)))
    (wt_nonneg s Q))) (fill hs hq hS hd (range N))

theorem progression_bound (hs : 1 < s) (h₁ : (s-1)*Z s ≤ 2) (h₂ : (s-1)*Mang s ≤ 2)
    (hq : 1 < Q) (hS : ∀ n ∈ S, Q < n ∧ n ≡ a [MOD Q]) :
    (s-1)*(∑ n ∈ S, pm s n) ≤ (6+6*Real.log Q)/Q := by
  have hc := load_limit hs hq hS
  have hl : (∑ n ∈ S, pm s n) ≤
      wt s Q * ((2+3*Real.log Q)*Z s + Mang s) := by
    rw [Real.log_mul (by norm_num) (by positivity)] at hc
    have hh := Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)
    have hd := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (Z_nonneg s))
      (wt_nonneg s Q)
    have he := mul_nonneg (wt_nonneg s Q) (Real.log_natCast_nonneg Q)
    linarith only [hc,hd,he]
  have hp : 0 ≤ 2+3*Real.log Q := by have := Real.log_natCast_nonneg Q; linarith
  apply (mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ s-1)).trans
  rw [mul_left_comm]
  calc
    _ ≤ wt s Q * (6+6*Real.log Q) := by
      apply mul_le_mul_of_nonneg_left _ (wt_nonneg _ _)
      linarith only [mul_le_mul_of_nonneg_left h₁ hp,h₂]
    _ ≤ (1/(Q:ℝ)) * (6+6*Real.log Q) :=
      mul_le_mul_of_nonneg_right (wt_le hs (by omega))
        (by have := Real.log_natCast_nonneg Q; linarith)
    _ = _ := by ring

end
end

section
-- Allow the one small member of a progression separately, using p > M^32 and t^32 <= bottom*p.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem log_denom {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    X * Real.log Y ≤ X^2+Y := by
  have h₀ := Real.log_le_self (Real.sqrt_nonneg Y)
  rw [Real.log_sqrt hy] at h₀
  nlinarith only [mul_le_mul_of_nonneg_left h₀ hx,Real.sq_sqrt hy,sq_nonneg (X-Real.sqrt Y)]

theorem high_loss {M D t C : ℕ} (hm : 0 < M) (hd : 0 < D) (ht : 0 < t)
    (hc : t^120 ≤ C*D) (hl : Real.log M ≤ 200*(t:ℝ)^80) :
    (M:ℝ)*t^30 * ((6+6*Real.log (↑(M*D):ℝ))/(↑(M*D):ℝ)) ≤
      6*(202*(C:ℝ)+1) := by
  have h₁ : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h₂ : (t:ℝ)^120 ≤ (C:ℝ)*D := by exact_mod_cast hc
  have h₃ : (t:ℝ)^30*(1+Real.log M) ≤ 201*(C:ℝ)*D := by
    calc
      _ ≤ (t:ℝ)^30*(201*(t:ℝ)^80) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith only [hl,one_le_pow₀ h₁ (n := 80)]
      _ = 201*(t:ℝ)^110 := by ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h₁
          (by decide : 110 ≤ 120)).trans h₂) (by norm_num)
  have h₄ : (t:ℝ)^30*Real.log D ≤ (C:ℝ)*D+D := by
    apply (log_denom (by positivity) (by positivity)).trans
    rw [←pow_mul]
    exact add_le_add ((pow_le_pow_right₀ h₁ (by decide : 30*2 ≤ 120)).trans h₂) le_rfl
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),←mul_div_assoc]
  apply (div_le_iff₀ (by positivity)).mpr
  have hh := mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (show (0:ℝ) ≤ M by positivity)
  linarith only [hh]

theorem low_log {p M t : ℕ} (ht : 0 < t) (hm : 0 < M)
    (h : M^32 < p) (he : t^32 ≤ bottom*p) :
    (M:ℝ)*t^30 * Real.log p ≤ 32*(bottom:ℝ)*p := by
  have hp : 0 < p := by omega
  have hb : 1 ≤ bottom := Nat.mul_pos (by decide) scale_pos
  have hi : p*(M*t^30)^32 ≤ (bottom*p)^32 := calc
    _ = M^32*(t^32)^30*p := by ring
    _ ≤ p*(bottom*p)^30*p := Nat.mul_le_mul_right _
      (Nat.mul_le_mul h.le (Nat.pow_le_pow_left he 30))
    _ = p^2*(bottom*p)^30 := by ring
    _ ≤ (bottom*p)^2*(bottom*p)^30 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left p hb) _)
    _ = _ := (pow_add _ 2 30).symm
  have hr : (p:ℝ) ≤ ((bottom:ℝ)*p/((M:ℝ)*t^30))^32 := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    exact_mod_cast hi
  have hx := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hx
  have hu := hx.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
    (by positivity))
  rw [←mul_div_assoc,le_div_iff₀ (by positivity)] at hu
  rw [mul_comm, mul_assoc (32:ℝ)]
  push_cast at hu
  exact hu

theorem low_loss {p M t : ℕ} {s : ℝ} (hs : 1 < s) (hs' : s ≤ 2)
    (ht : 0 < t) (hm : 0 < M) (h : M^32 < p) (he : t^32 ≤ bottom*p) :
    (M:ℝ)*t^30*((s-1)*pm s p) ≤ 32*(bottom:ℝ) := by
  have hp : 0 < p := by omega
  have hh : (s-1)*pm s p ≤ Real.log p / p := calc
    _ ≤ pm s p := mul_le_of_le_one_left (pm_nonneg s p) (by linarith)
    _ ≤ Real.log p * (1/(p:ℝ)) := mul_le_mul vonMangoldt_le_log (wt_le hs hp)
      (wt_nonneg s p) (Real.log_natCast_nonneg p)
    _ = _ := by ring
  apply (mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ (M:ℝ)*t^30)).trans
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact low_log ht hm h he

end
end

section
-- The total weight of one record after normalization by M*(s-1) is O(t^(-30)).
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def pay (M : ℕ) (s : ℝ) (p : ℕ) := (M:ℝ)*((s-1)*pm s p)

theorem pay_nonneg (M : ℕ) {s : ℝ} (hs : 1 < s) (p : ℕ) : 0 ≤ pay M s p :=
  mul_nonneg (by positivity) (mul_nonneg (by linarith) (pm_nonneg s p))

def price (C : ℕ) := 6*(202*(C:ℝ)+1)+32*(bottom:ℝ)

theorem price_pos (C : ℕ) : 0 < price C := by unfold price; positivity

structure Near (s : ℝ) : Prop where
  lo : 1 < s
  hi : s ≤ 2
  z : (s-1)*Z s ≤ 2
  l : (s-1)*Mang s ≤ 2

theorem often : ∀ᶠ s : ℝ in 𝓝[>] 1, Near s := by
  filter_upwards [near_bounds] with s hs
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2⟩

theorem small_members {M D t : ℕ} {s : ℝ} {S : Finset ℕ} (h : Near s) (hm : 0 < M)
    (ht : 0 < t) (h₁ : ∀ p ∈ S, M^32 < p ∧ t^32 ≤ bottom*p ∧ p ≤ M*D)
    (h₂ : ∀ p ∈ S, ∀ q ∈ S, p ≡ q [MOD M*D]) :
    (M:ℝ)*t^30*((s-1)*(∑ p ∈ S, pm s p)) ≤ 32*(bottom:ℝ) := by
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he,sum_empty,mul_zero,mul_zero]
    positivity
  have ha := h₁ p hp
  rw [sum_eq_single_of_mem p hp]
  · exact low_loss h.lo h.hi ht hm ha.1 ha.2.1
  intro q hq hn
  have hb := h₁ q hq
  have he := Nat.ModEq.sub_right (by omega : 1 ≤ p) (by omega : 1 ≤ q)
    (h₂ p hp q hq)
  have := he.eq_of_lt_of_lt (by omega) (by omega)
  omega

theorem cluster_bound {M D t C : ℕ} {s : ℝ} {S : Finset ℕ} (h : Near s)
    (hm : 1 < M) (hd : 0 < D) (ht : 0 < t)
    (hc : t^120 ≤ C*D) (hl : Real.log M ≤ 200*(t:ℝ)^80)
    (h₁ : ∀ p ∈ S, M^32 < p ∧ t^32 ≤ bottom*p)
    (h₂ : ∀ p ∈ S, ∀ q ∈ S, p ≡ q [MOD M*D]) :
    (∑ p ∈ S, pay M s p) ≤ price C/(t:ℝ)^30 := by
  have hm' : 0 < M := by omega
  have hq : 1 < M*D := hm.trans_le (Nat.le_mul_of_pos_right _ hd)
  rcases S.eq_empty_or_nonempty with he|⟨a,ha⟩
  · rw [he,sum_empty]
    exact div_nonneg (price_pos C).le (by positivity)
  let A := S.filter fun p => M*D < p
  let B := S.filter fun p => ¬M*D < p
  have hx : ∀ p ∈ A, M*D < p ∧ p ≡ a [MOD M*D] :=
    fun p hp => ⟨(mem_filter.mp hp).2,h₂ p (mem_filter.mp hp).1 a ha⟩
  have hu := (mul_le_mul_of_nonneg_left (progression_bound h.lo h.z h.l hq hx)
    (show 0 ≤ (M:ℝ)*t^30 by positivity)).trans (high_loss hm' hd ht hc hl)
  have hv : ∀ p ∈ B, M^32 < p ∧ t^32 ≤ bottom*p ∧ p ≤ M*D := by
    intro p hp
    obtain ⟨hS,hp'⟩ := mem_filter.mp hp
    exact ⟨(h₁ p hS).1,(h₁ p hS).2,le_of_not_gt hp'⟩
  have hw := small_members h hm' ht hv (fun p hp q hq' =>
    h₂ p (mem_filter.mp hp).1 q (mem_filter.mp hq').1)
  rw [le_div_iff₀ (by positivity)]
  unfold pay
  rw [←mul_sum,←mul_sum,←sum_filter_add_sum_filter_not S (fun p => M*D < p)]
  apply le_trans _ (add_le_add hu hw)
  unfold A B
  exact le_of_eq (by ring)

end
end

section
-- Summing O(t^26) records leaves a convergent fourth-power tail.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def enclosed (t : ℕ) (p : ℕ) := ∃ z ∈ table t, occurs t z p

def gapEstimate (C : ℕ) : Prop :=
  ∀ {p U V t : ℕ} {z : Record}, Class p U V → occurs t z p → t^120 ≤ C*modulus (U*V) z

theorem for_record {M C U V a t : ℕ} {s : ℝ} {S : Finset ℕ} {z : Record}
    (h : Near s) (hc : gapEstimate C) (f : Class a U V) (hM : M=U*V)
    (hm : 1 < M) (ht : 0 < t) (hl : Real.log M ≤ 200*(t:ℝ)^80)
    (hS : ∀ p ∈ S, M^32 < p ∧ p ≡ a [MOD M] ∧ occurs t z p) :
    (∑ p ∈ S, pay M s p) ≤ price C/(t:ℝ)^30 := by
  subst M
  rcases S.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he,sum_empty]
    exact div_nonneg (price_pos C).le (by positivity)
  obtain ⟨_,hg,hz⟩ := hS x hx
  refine cluster_bound h hm (hz.pos _) ht (hc (f.shift hg) hz) hl ?_ ?_
  · exact fun p hp => ⟨(hS p hp).1,(hS p hp).2.2.1⟩
  intro p hp q hq
  obtain ⟨_,h₁,h₂⟩ := hS p hp
  obtain ⟨_,h₃,h₄⟩ := hS q hq
  exact h₂.congr h₄ (h₁.trans h₃.symm)

theorem for_band {M C A U V a t : ℕ} {s : ℝ} {S : Finset ℕ}
    (h : Near s) (hc : gapEstimate C) (f : Class a U V) (hM : M=U*V)
    (hm : 1 < M) (ht : 0 < t) (hl : Real.log M ≤ 200*(t:ℝ)^80)
    (hA : (table t).card ≤ A*t^26)
    (hS : ∀ p ∈ S, M^32 < p ∧ p ≡ a [MOD M] ∧ enclosed t p) :
    (∑ p ∈ S, pay M s p) ≤ ((A:ℝ)*price C)*(1/(t:ℝ)^4) := by
  classical
  let F (z : Record) := S.filter (occurs t z)
  have hg : ∀ p ∈ S, pay M s p ≠ 0 → ∃ z ∈ table t, p ∈ F z := by
    intro p hp _
    obtain ⟨z,hz,hp'⟩ := (hS p hp).2.2
    exact ⟨z,hz,mem_filter.mpr ⟨hp,hp'⟩⟩
  refine (sum_cover S _ _ _ (pay_nonneg M h.lo) hg).trans ?_
  calc
    _ ≤ ∑ _z ∈ table t, price C/(t:ℝ)^30 := by
      refine sum_le_sum fun z _ => for_record (z := z) h hc f hM hm ht hl ?_
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      exact ⟨(hS p hp).1,(hS p hp).2.1,he⟩
    _ = ((table t).card : ℝ) * (price C/(t:ℝ)^30) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ((A:ℝ)*t^26)*(price C/(t:ℝ)^30) := mul_le_mul_of_nonneg_right
      (by exact_mod_cast hA) (div_nonneg (price_pos C).le (by positivity))
    _ = _ := by field_simp

end
end

section
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
def tailSmall (K : ℝ) (T : ℕ) : Prop :=
  ∀ I : Finset ℕ, (∀ t ∈ I, T ≤ t) → ∑ t ∈ I, K * (1/(t:ℝ)^4) < 1/2

theorem choose_tail {K : ℝ} (hK : 0 ≤ K) : ∃ T : ℕ, 8^64 ≤ T ∧ tailSmall K T := by
  let f := fun n : ℕ => K * (1/(n:ℝ)^4)
  have hf : Summable f :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 4)).mul_left K
  have ht := hf.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (show (∑' n, f n)-1/2 < ∑' n, f n by linarith))
  obtain ⟨T,h₀,h₁⟩ := ((eventually_ge_atTop (8^64)).and ht).exists
  refine ⟨T,h₀,fun I hI => ?_⟩
  have hd : Disjoint (range T) I :=
    disjoint_left.mpr fun n hn hi => (mem_range.mp hn).not_ge (hI n hi)
  have hh := hf.sum_le_tsum (range T ∪ I) (fun n _ => by unfold f; positivity)
  rw [sum_union hd] at hh
  change (∑' n, f n)-1/2 < ∑ n ∈ range T, f n at h₁
  change ∑ n ∈ I, f n < 1/2
  linarith only [h₁,hh]

theorem finite_bands {T : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, ∃ t ≥ T, enclosed t p) :
    ∃ I : Finset ℕ, (∀ t ∈ I, T ≤ t) ∧ ∀ p ∈ S, ∃ t ∈ I, enclosed t p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp⟩
  | @insert x S hx ih =>
    obtain ⟨t,ht,he⟩ := hS x (mem_insert_self _ _)
    obtain ⟨I,hI,hw⟩ := ih (fun p hp => hS p (mem_insert_of_mem hp))
    refine ⟨insert t I,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | h
      · exact ht
      exact hI _ h
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact ⟨t,mem_insert_self _ _,he⟩
    obtain ⟨j,hj,hp'⟩ := hw p h
    exact ⟨j,mem_insert_of_mem hj,hp'⟩

end
end

section
-- Once the threshold T is chosen, the total weight of hits above a fixed initial cutoff is
-- strictly less than one half.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem one_lt_base {T : ℕ} (ht : 0 < T) : 1 < base T := by
  have : 1 < 10*T^40 := by have h := one_le_pow₀ (show 1 ≤ T from ht) (n := 40); omega
  exact (Nat.one_lt_factorial.mpr this).trans_le (Nat.le_self_pow (by decide) _)

theorem upper {T C A U V a : ℕ} {s : ℝ} {S : Finset ℕ}
    (hT : 8^64 ≤ T) (htail : tailSmall ((A:ℝ)*price C) T)
    (hc : gapEstimate C) (hA : ∀ t : ℕ, 0 < t → (table t).card ≤ A*t^26)
    (f : Class a U V) (hM : U*V=base T) (h : Near s)
    (hS : ∀ p ∈ S, (U*V)^32 < p ∧ p ≡ a [MOD U*V] ∧
      6*T^40+300 < p ∧ p.Prime ∧ ¬InSeq p) :
    ∑ p ∈ S, pay (U*V) s p < 1/2 := by
  classical
  have ht : 0 < T := by omega
  have hm : 1 < U*V := hM.symm ▸ one_lt_base ht
  have he : ∀ p ∈ S, ∃ t ≥ T, enclosed t p := by
    intro p hp
    obtain ⟨_,ha,hl,hp',hs⟩ := hS p hp
    exact cover hT (f.context hM ht ha hl) hp' hs
  obtain ⟨I,hI,hu⟩ := finite_bands he
  let F (t : ℕ) := S.filter (enclosed t)
  have hw : ∀ p ∈ S, pay (U*V) s p ≠ 0 → ∃ t ∈ I, p ∈ F t := by
    intro p hp _
    obtain ⟨t,hi,he⟩ := hu p hp
    exact ⟨t,hi,mem_filter.mpr ⟨hp,he⟩⟩
  apply (sum_cover S I F _ (pay_nonneg _ h.lo) hw).trans_lt
  apply lt_of_le_of_lt _ (htail I hI)
  refine sum_le_sum fun t hi => ?_
  have h₀ := hI t hi
  have h₁ := ht.trans_le h₀
  have hl : Real.log (U*V : ℕ) ≤ 200*(t:ℝ)^80 := by
    rw [hM]
    exact (base_log ht).trans (by gcongr)
  refine for_band h hc f rfl hm h₁ hl (hA t h₁) ?_
  intro p hp
  obtain ⟨hp,hp'⟩ := mem_filter.mp hp
  exact ⟨(hS p hp).1,(hS p hp).2.1,hp'⟩

end
end

section
-- Large primes in the base class have more weight than all the possible hits. This holds beyond
-- every prescribed cutoff.
open Real Filter Topology ArithmeticFunction ArithmeticFunction.vonMangoldt
noncomputable section
theorem enough {s : ℝ} {M : ℕ} {S : Finset ℕ} (h : Near s) (hm : 0 < M)
    (hs : (2*(M:ℝ))⁻¹ / (s-1) < ∑ n ∈ S, pm s n) :
    1/2 < ∑ n ∈ S, pay M s n := by
  have h₀ := sub_pos.mpr h.lo
  rw [div_lt_iff₀ h₀] at hs
  unfold pay
  rw [←mul_sum,←mul_sum]
  calc
    _ = (M:ℝ) * (2*(M:ℝ))⁻¹ := by field_simp
    _ < _ := mul_lt_mul_of_pos_left (hs.trans_eq (mul_comm _ _)) (by positivity)

theorem concentrated : ∃ T a : ℕ, 8^64 ≤ T ∧ a.Coprime (base T) ∧
    ∀ N : ℕ, ∃ p > N, p ≡ a [MOD base T] ∧ InSeq p := by
  obtain ⟨C,_,hc⟩ := large_modulus
  obtain ⟨A,hA⟩ := count_table
  obtain ⟨T,hT,htail⟩ := choose_tail (mul_nonneg (Nat.cast_nonneg A) (price_pos C).le)
  obtain ⟨a,U,V,f,hM⟩ := base_exists T
  refine ⟨T,a,hT,by rw [←hM]; exact f.base_coprime,?_⟩
  intro N
  have hm : 0 < U*V := by rw [hM]; exact base_pos T
  obtain ⟨s,hs,S,hS,hl⟩ := (often.and (plentiful hm f.base_coprime
    (max N (max ((U*V)^32) (6*T^40+300))))).exists
  by_contra! hx
  have hu := upper (S := S) hT htail hc hA f hM hs
  apply (enough hs hm hl).not_ge
  apply le_of_lt
  apply hu
  intro p hp
  obtain ⟨ht,hp',ha⟩ := hS p hp
  exact ⟨by omega,ha,by omega,hp',hx p (by omega) (by rwa [←hM])⟩

theorem infinite : Set.Infinite {p : ℕ | InSeq p} := by
  obtain ⟨_,_,_,_,h⟩ := concentrated
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨p,hp,_,he⟩ := h N
  exact ⟨p,he,hp⟩

end
end

end Chap

theorem OMA.solution : type_of% @OMA.S_oeis_a396785.main := Chap.infinite
