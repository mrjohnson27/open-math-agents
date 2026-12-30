import OMAReductions.R_oeis_a326929_R1_H2_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A326929 and the 8u case in #414773.
namespace OMA.R_oeis_a326929_R1_H2_R1_H3_R1
open OMA.S_oeis_a326929 OMA.R_oeis_a326929_R1_H2_R1 Finset

lemma inDigits (n : ℕ) (h : ∀ i : ℕ, n/10^i%10 ≤ 1) :
    ∀ d ∈ Nat.digits 10 n, d ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n; simp
    rw [Nat.digits_def' (by decide) (by omega : 0<n)]
    intro d hd
    rcases List.mem_cons.mp hd with rfl|t
    · simpa using h 0
    apply ih (n/10) (Nat.div_lt_self (by omega) (by decide)) _ d t
    intro i
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i+1)

/- Wrapping a shorter binary palindrome in a matching digit generates
the candidates below the cutoff. Gcd gives a short composite witness. -/
set_option maxHeartbeats 4200000 in
set_option maxRecDepth 5000 in
lemma primeBound (p : ℕ) (hp : p.Prime) (pal : Pal p)
    (b : ∀ i : ℕ, p/10^i%10 ≤ 1)
    (last : p%10000=1 ∨ p%10000=1111) : 100000000000000 ≤ p := by
  by_contra! sm
  have large := bigPrime p hp b last
  let base : List (List ℕ) := [[],[0],[1]]
  let grow (s : List (List ℕ)) :=
    base ++ s.map (fun l => 0::(l ++ [0])) ++ s.map (fun l => 1::(l ++ [1]))
  have mem (n : ℕ) (l : List ℕ) (hl : l.Palindrome) (hb : ∀ d ∈ l, d ≤ 1)
      (hn : l.length ≤ 2*n+1) : l ∈ Nat.rec (motive:=fun _ => List (List ℕ)) base (fun _ => grow) n := by
    induction n generalizing l with
    | zero =>
      cases hl with
      | nil => exact List.mem_cons_self
      | singleton d =>
        have hd := hb d (by simp)
        change [d] ∈ base
        interval_cases d <;> decide
      | @cons_concat d l hp => simp at hn
    | succ n ih =>
      change l ∈ grow _
      unfold grow
      rw [List.mem_append,List.mem_append]
      cases hl with
      | nil => exact Or.inl (Or.inl (by simp [base]))
      | singleton d =>
        have hd := hb d (by simp)
        exact Or.inl (Or.inl (by interval_cases d <;> decide))
      | @cons_concat d l hp =>
        have h := ih l hp (fun e he => hb e (by simp [he])) (by simp at hn; omega)
        have hd := hb d (by simp)
        rcases (by omega : d = 0 ∨ d = 1) with rfl|rfl
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨_,h,rfl⟩))
        · exact Or.inr (List.mem_map.mpr ⟨_,h,rfl⟩)
  let C : ℕ := 3*7*11*17*41*43*53*59*73*101*239*21649
  have check : ∀ l ∈ Nat.rec (motive:=fun _ => List (List ℕ)) base (fun _ => grow) 7,
      let a := Nat.ofDigits 10 l
      100000 ≤ a → a < 100000000000000 → a%10000=1 ∨ a%10000=1111 →
        1 < Nat.gcd a C ∧ Nat.gcd a C < a := by
    unfold grow base C
    decide +kernel
  have hlen : (Nat.digits 10 p).length ≤ 14 :=
    (Nat.digits_length_le_iff (by decide : 1<10) p).mpr sm
  have c := check _ (mem 7 _ (List.Palindrome.of_reverse_eq pal) (inDigits p b) (by omega))
  dsimp only at c
  rw [Nat.ofDigits_digits] at c
  have s := c large sm last
  rcases hp.eq_one_or_self_of_dvd _ (Nat.gcd_dvd_left p C) with e|e <;> omega

/- A factor ending in 0001 contributes no mixed term modulo ten
million to twice the mean. The exceptional factor ends in 1111. -/
set_option maxHeartbeats 1800000 in
lemma light (p v a b : ℕ) (hp : p%10000=1) (hv : v%10000=1)
    (ha : p+1=2*a) (hb : ∃ d : ℕ, v+1=2*b+10000000*d) :
    ∃ d : ℕ, p*v+1=2*(a*b)+10000000*d := by
  obtain ⟨d,hd⟩ := hb
  let i := p/10000
  let j := v/10000
  have x : p=1+10000*i := by unfold i; omega
  have y : v=1+10000*j := by unfold j; omega
  refine ⟨a*d+5*i*j,?_⟩
  have e : p*v+1 = a*(v+1)+50000000*i*j := by
    have h : a=1+5000*i := by omega
    rw [x,y,h]
    ring
  rw [e,hd]
  ring

set_option maxHeartbeats 1800000 in
lemma heavy (p v a b : ℕ) (hp : p%10000=1)
    (ha : p+1=2*a)
    (h : ∃ x y d : ℕ, v=x*y ∧ x%10000=1111 ∧ y%10000=1 ∧ x.Prime ∧
        (x+1)*(y+1)=4*b+20000000*d) :
    ∃ x y d : ℕ, p*v=x*y ∧ x%10000=1111 ∧ y%10000=1 ∧ x.Prime ∧
        (x+1)*(y+1)=4*(a*b)+20000000*d := by
  obtain ⟨x,y,d,rfl,hx,hy,hpr,eq⟩ := h
  let i := p/10000
  let j := y/10000
  have ep : p=1+10000*i := by unfold i; omega
  have ey : y=1+10000*j := by unfold j; omega
  refine ⟨x,p*y,a*d+5*((x+1)/2)*i*j,by ring,hx,by rw [Nat.mul_mod,hp,hy],hpr,?_⟩
  have e : p*y+1 = a*(y+1)+50000000*i*j := by
    have h : a=1+5000*i := by omega
    rw [ep,ey,h]
    ring
  calc
    _ = a*((x+1)*(y+1)) + (x+1)*(50000000*i*j) := by rw [e]; ring
    _ = _ := by
      conv_lhs => rw [eq,show x+1=2*((x+1)/2) by omega]
      ring

/- Track the divisor sum, the product of the means of the individual
prime factors, and the seven-digit congruence in the same induction. -/
set_option maxHeartbeats 4500000 in
lemma book (u : ℕ) (ou : Odd u)
    (all : ∀ d : ℕ, d ∣ u → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 1) :
    ∃ r b : ℕ, u.divisors.card=2^r ∧ (∑ d ∈ u.divisors,d)=2^r*b ∧
      ((2 ∣ b ↔ u%100=11) ∧ (u%10000=1 → b%5000=1) ∧
        ((4 ∣ b ∧ ¬8 ∣ b) → u%10000=1111 ∧ b%5000=556)) ∧
      (u%10000=1 → ∃ d : ℕ, u+1=2*b+10000000*d) ∧
      ((4 ∣ b ∧ ¬8 ∣ b) → ∃ x y d : ℕ, u=x*y ∧ x%10000=1111 ∧ y%10000=1 ∧ x.Prime ∧
        (x+1)*(y+1)=4*b+20000000*d) ∧
      (u%10000=1 ∨ (4 ∣ b ∧ ¬8 ∣ b) →
        100000000000000^r ≤ u ∧ u ≤ 2^r*b ∧
        100000000000000*(2^r*b) ≤ 100000000000000*u+r*(2^r*b)) := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    by_cases unit : u=1
    · subst u
      refine ⟨0,1,by simp,by simp,by norm_num,fun _ => ⟨0,rfl⟩,?_,?_⟩
      · intro h; omega
      · intro _; norm_num
    obtain ⟨p,hp,v,rfl⟩ := Nat.exists_prime_and_dvd unit
    have op := ou.of_dvd_nat (dvd_mul_right p v)
    have ov := ou.of_dvd_nat (dvd_mul_left v p)
    have av : ∀ d : ℕ, d ∣ v → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 1 :=
      fun d h => all d (dvd_mul_of_dvd_right h p)
    obtain ⟨pal,ap⟩ := all p (dvd_mul_right _ _)
    have cop : p.Coprime v := by
      apply hp.coprime_iff_not_dvd.mpr
      intro dv
      apply cap p 1 hp.one_lt op (by decide)
      intro n h
      exact (all _ ((pow_dvd_pow p h).trans
        (show p^2 ∣ p*v by rw [pow_two];exact Nat.mul_dvd_mul_left p dv))).2
    have vp : 0<v := by rw [Nat.odd_iff] at ov;omega
    have pv : v < p*v := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt vp
    obtain ⟨r,b,hc,hs,g,li,he,bd⟩ := ih v pv ov av
    let a := (p+1)/2
    have ea : p+1=2*a := by dsimp [a];rw [Nat.odd_iff] at op;omega
    have e : 2^(r+1)*(a*b)=(p+1)*(2^r*b) := by rw [pow_succ,ea];ring
    have lf := lowFactors p v op ov ap (av v dvd_rfl).2 (all _ dvd_rfl).2
    have ma := markPrime p op ap
    have mm := markMul p v a b lf ma g
    refine ⟨r+1,a*b,?_,?_,mm.1,?_,?_,?_⟩
    · rw [cop.card_divisors_mul,hp.divisors,hc,pow_succ']
      simp [Ne.symm hp.ne_one]
    · rw [cop.sum_divisors_mul,hp.divisors,hs,e]
      simp [Ne.symm hp.ne_one,add_comm]
    · intro t
      exact light p v a b (lf.1 t).1 (lf.1 t).2 ea (li (lf.1 t).2)
    · intro t
      rcases (mm.2 (Or.inr t)).1 with z|z
      · have na : ¬2 ∣ a := mt ma.1.mp (by omega)
        have co := (Nat.prime_two.coprime_iff_not_dvd.mpr na).pow_left 2
        have bv : 4 ∣ b ∧ ¬8 ∣ b :=
          ⟨co.dvd_of_dvd_mul_left t.1,fun d => t.2 (dvd_mul_of_dvd_right d a)⟩
        exact heavy _ _ _ _ z ea (he bv)
      · have y := lf.2.1 z
        obtain ⟨d,hd⟩ := li y
        refine ⟨p,v,a*d,rfl,z,y,hp,?_⟩
        rw [ea,hd]
        ring
    · intro z
      have large := primeBound p hp pal ap (mm.2 z).1
      obtain ⟨vl,small,big⟩ := bd (mm.2 z).2
      rw [e,pow_succ' 100000000000000]
      refine ⟨Nat.mul_le_mul large vl,Nat.mul_le_mul (by omega) small,?_⟩
      have q := Nat.mul_le_mul_left p big
      have l := Nat.mul_le_mul_right (2^r*b) large
      nlinarith only [q,l,Nat.zero_le (r*(2^r*b)),Nat.zero_le (2^r*b)]

lemma residues (x y m d : ℕ) (hx : x%10000=1111) (hy : y%10000=1)
    (e : 15*((x+1)*(y+1))=16*m+300000000*d) :
    (m%10000000)%1250000 =
    15*(x%10000000+1)*(y%10000000+1)/16%1250000 := by
  let p := x%10000000
  let v := y%10000000
  let i := x/10000000
  let j := y/10000000
  have a : p+1=2*((p+1)/2) := by unfold p; omega
  have b : v+1=2*((v+1)/2) := by unfold v; omega
  have X : x+1=(p+1)+10000000*i := by unfold p i; omega
  have Y : y+1=(v+1)+10000000*j := by unfold v j; omega
  have z : 15*((x+1)*(y+1))=15*(p+1)*(v+1)+20000000*
      (15*(i*((v+1)/2)+j*((p+1)/2)+5000000*i*j)) := by
    rw [X,Y]
    let s := (p+1)/2
    let t := (v+1)/2
    suffices ∀ P V : ℕ, P=2*s → V=2*t →
        15*((P+10000000*i)*(V+10000000*j))=15*P*V+20000000*
        (15*(i*t+j*s+5000000*i*j)) from this _ _ a b
    rintro _ _ rfl rfl
    ring
  change (m%10000000)%1250000=15*(p+1)*(v+1)/16%1250000
  omega

lemma patterns (x : ℕ) (b : ∀ i : ℕ, x/10^i%10 ≤ 1) :
    (x%10000=1111 →
      x%10000000 ∈ ([1111,1001111,101111,1101111,11111,1011111,111111,1111111] : List ℕ)) ∧
    (x%10000=1 →
      x%10000000 ∈ ([1,1000001,100001,1100001,10001,1010001,110001,1110001] : List ℕ)) ∧
    (x%10000000/10000%10 ≤ 1 ∧ x%10000000/100000%10 ≤ 1 ∧ x%10000000/1000000%10 ≤ 1) := by
  have h4 := b 4
  have h5 := b 5
  have h6 := b 6
  norm_num at h4 h5 h6
  have a : x/10000%10=0 ∨ x/10000%10=1 := by omega
  have c : x/100000%10=0 ∨ x/100000%10=1 := by omega
  have d : x/1000000%10=0 ∨ x/1000000%10=1 := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases a with a|a <;> rcases c with c|c <;> rcases d with d|d <;> omega

lemma thinTail (s : List ℕ) (h : ∀ d ∈ s, d ≤ 1) :
    9*Nat.ofDigits 10 s < 10^s.length := by
  induction s with
  | nil => simp
  | cons d l ih =>
    have a := ih (fun e he => h e (by simp [he]))
    have b := h d (by simp)
    rw [Nat.ofDigits_cons,List.length_cons,pow_succ]
    omega

set_option maxHeartbeats 2100000 in
lemma seven (n : ℕ) (big : 1000000 ≤ n) (pal : Pal n) :
    let z := n%10000000
    let x := z/1%10*1000000 + z/10%10*100000 + z/100%10*10000 + z/1000%10*1000 +
      z/10000%10*100 + z/100000%10*10 + z/1000000%10*1
    ∃ i : ℕ, x*10^i ≤ n ∧ n < (x+1)*10^i ∧
      ((∀ j : ℕ, n/10^j%10 ≤ 1) → 9*n < (9*x+1)*10^i) := by
  intro z x
  let l := [n%10,n/10%10,n/100%10,n/1000%10,n/10000%10,n/100000%10,n/1000000%10]
  let t := Nat.digits 10 (n/10000000)
  have e : Nat.digits 10 n = l++t := by
    unfold l t
    rw [Nat.digits_def' (by decide) (by omega : 0<n),
      Nat.digits_def' (by decide) (by omega : 0<n/10),
      Nat.div_div_eq_div_mul,show 10*10=100 by rfl,
      Nat.digits_def' (by decide) (by omega : 0<n/100),
      Nat.div_div_eq_div_mul,show 100*10=1000 by rfl,
      Nat.digits_def' (by decide) (by omega : 0<n/1000),
      Nat.div_div_eq_div_mul,show 1000*10=10000 by rfl,
      Nat.digits_def' (by decide) (by omega : 0<n/10000),
      Nat.div_div_eq_div_mul,show 10000*10=100000 by rfl,
      Nat.digits_def' (by decide) (by omega : 0<n/100000),
      Nat.div_div_eq_div_mul,show 100000*10=1000000 by rfl,
      Nat.digits_def' (by decide) (by omega : 0<n/1000000),
      Nat.div_div_eq_div_mul,show 1000000*10=10000000 by rfl]
    rfl
  have eq : Nat.ofDigits 10 l.reverse=x := by
    have md (a : ℕ) (ha : a*10 ∣ 10000000) : z/a%10=n/a%10 := by
      rw [← Nat.mod_mul_right_div_self,← Nat.mod_mul_right_div_self n]
      exact congrArg (fun t : ℕ => t/a) (Nat.mod_mod_of_dvd n ha)
    unfold l x
    rw [md 1 (by decide),
        md 10 (by decide),
        md 100 (by decide),
        md 1000 (by decide),
        md 10000 (by decide),
        md 100000 (by decide),
        md 1000000 (by decide)]
    simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
      Nat.ofDigits_cons,Nat.ofDigits_nil,Nat.div_one]
    ring
  have b := mirror n pal l t e
  rw [eq] at b
  refine ⟨_,b.1,b.2,?_⟩
  intro h
  have ht : ∀ d ∈ t.reverse, d ≤ 1 := by
    intro d hd
    apply inDigits _ h
    rw [e,List.mem_append]
    exact Or.inr (List.mem_reverse.mp hd)
  have bound := thinTail _ ht
  have s : Nat.ofDigits 10 (t.reverse++l.reverse)=n := by
    rw [← List.reverse_append,← e,pal,Nat.ofDigits_digits]
  rw [Nat.ofDigits_append, List.length_reverse,eq] at s
  rw [List.length_reverse] at bound
  linarith only [s,bound]

/- Work with natural numbers throughout. If F=10^f and T=10^t, the
two comparisons force f=t+k. The modular inverse then recovers r. -/
set_option maxHeartbeats 2500000 in
lemma force (r k a b c d f t Z : ℕ) (hr : r < 309703)
    (_hd : 0 < d) (hb : 0 < b)
    (ek : 0 < k) (left : 115*b*10^(k-1) < 100*a) (right : c < d*10^(k+1))
    (test : let s := k*70777%325147
            309703 ≤ s ∨ 100000000*c < (100000000+36*s)*(d*10^k) ∨
            100000000*(b*10^k) < (100000000-37*s)*a)
    (a1 : a*10^t < b*Z) (a2 : d*Z < c*10^t)
    (lo : (100000000+36*r)*10^f ≤ 100000000*Z)
    (hi : 100000000*Z ≤ 100000000*10^f + 37*r*Z)
    (ef : ∃ j i : ℕ, f = 97879*r+325147*j ∧ t = 325147*i) :
    False := by
  have h : 100*Z ≤ 115*10^f := by
    have e := Nat.mul_le_mul_right Z (show 37*r ≤ 11500000 by omega)
    omega
  have l : 10^f ≤ Z := by
    rw [Nat.add_mul] at lo
    omega
  have low : k-1+t < f := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp
    rw [pow_add]
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 115*b)
    have q := Nat.mul_lt_mul_of_pos_right left (by positivity : 0<10^t)
    have v := Nat.mul_le_mul_left b h
    linarith only [a1,q,v]
  have high : f < k+1+t := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<10)).mp
    rw [pow_add]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le d)
    have q := Nat.mul_lt_mul_of_pos_right right (by positivity : 0<10^t)
    linarith only [a2,q,Nat.mul_le_mul_left d l]
  have eq : f=k+t := by omega
  obtain ⟨j,i,eqf,eqt⟩ := ef
  have rs : k*70777%325147=r := by
    omega
  rw [eq,pow_add] at lo hi
  dsimp only at test
  rw [rs] at test
  rcases test with e|e|e
  · omega
  · have q := Nat.mul_lt_mul_of_pos_right e (by positivity : 0<10^t)
    linarith only [Nat.mul_le_mul_left d lo,q,a2]
  · have h : (100000000-37*r)*Z ≤ 100000000*10^k*10^t := by
      rw [Nat.sub_mul]
      rw [← mul_assoc] at hi
      omega
    have q := Nat.mul_lt_mul_of_pos_right e (by positivity : 0<10^t)
    have v := Nat.mul_le_mul_left (100000000-37*r) a1.le
    linarith only [Nat.mul_le_mul_left b h,q,v]

lemma rate (z w : ℕ) (a : 100000036*w ≤ 100000000*z)
    (b : 100000000*z ≤ 100000037*w) (r : ℕ) :
    (100000000+36*r)*w^r ≤ 100000000*z^r ∧
    100000000*z^r ≤ 100000000*w^r + 37*r*z^r := by
  have le : w ≤ z := by omega
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    constructor
    · have q := Nat.mul_le_mul_right z ih.1
      have m := Nat.mul_le_mul_left (w^r) a
      have n := Nat.mul_le_mul_left (r*w^r) le
      linarith only [q,m,n]
    · have q := Nat.mul_le_mul_right w ih.2
      have m := Nat.mul_le_mul_left (z^r) b
      have n := Nat.mul_le_mul_left ((r+1)*z^r) le
      linarith only [q,m,n]

/- The convergent 97879/325147 to the base-ten logarithm of two
allows us to use the integer power comparisons in the table. -/
set_option maxHeartbeats 1800000 in
lemma powerControl (r j : ℕ) :
    (100000000+36*r)*10^(97879*r+325147*j) ≤ 100000000*(2^r*10^j)^325147 ∧
    100000000*(2^r*10^j)^325147 ≤ 100000000*10^(97879*r+325147*j) +
      37*r*(2^r*10^j)^325147 := by
  have p : 100000036 * (10:ℕ)^97879 ≤ 100000000 * 2^325147 ∧
      100000000 * 2^325147 ≤ 100000037 * 10^97879 := by decide +kernel
  obtain ⟨l,h⟩ := rate _ _ p.1 p.2 r
  have e : (2^r*10^j:ℕ)^325147=(2^325147)^r*10^(325147*j) := by
    rw [mul_pow,← pow_mul,← pow_mul, ← pow_mul, Nat.mul_comm r, Nat.mul_comm j]
  rw [e, pow_add, pow_mul 10 97879, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← add_mul]
  exact ⟨Nat.mul_le_mul_right _ l,Nat.mul_le_mul_right _ h⟩

/- The third column is a candidate exponent for each pair of leading
blocks. The two finite computations check the power comparisons and
the completeness of this table independently. -/
set_option maxHeartbeats 13000000 in
set_option maxRecDepth 6000 in
lemma powerTable (p v u m : ℕ)
    (hp : p ∈ ([1111,1001111,101111,1101111,11111,1011111,111111,1111111] : List ℕ))
    (hv : v ∈ ([1,1000001,100001,1100001,10001,1010001,110001,1110001] : List ℕ))
    (hu : u = p*v%10000000)
    (hb : u/10000%10 ≤ 1 ∧ u/100000%10 ≤ 1 ∧ u/1000000%10 ≤ 1)
    (hm : m < 10000000)
    (he : m%1250000 = 15*(p+1)*(v+1)/16%1250000) :
    let rev := fun z : ℕ => z/1%10*1000000 + z/10%10*100000 + z/100%10*10000 + z/1000%10*1000 + z/10000%10*100 + z/100000%10*10 + z/1000000%10*1
    let x := rev u
    let y := rev m
    0 < y ∧ ∃ k : ℕ,
      let a := (75*x)^325147
      let b := (2*(y+1))^325147
      let c := (75*(9*x+1)*100000001)^325147
      let d := (18*y*100000000)^325147
      let s := k*70777%325147
      0 < k ∧ 115*b*10^(k-1) < 100*a ∧ c < d*10^(k+1) ∧
      (309703 ≤ s ∨ 100000000*c < (100000000+36*s)*(d*10^k) ∨
        100000000*(b*10^k) < (100000000-37*s)*a) := by
  let rev := fun z : ℕ => z/1%10*1000000 + z/10%10*100000 + z/100%10*10000 + z/1000%10*1000 + z/10000%10*100 + z/100000%10*10 + z/1000000%10*1
  let tab : List (ℕ × ℕ × ℕ) := [
    (1111000,5802000,278380),(1111000,5802005,278380),(1111000,5802052,278379),(1111000,5802057,278378),
    (1111000,5802521,278367),(1111000,5802526,278367),(1111000,5802573,278366),(1111000,5802578,278366),
    (1111001,5802000,278380),(1111001,5802005,278380),(1111001,5802052,278379),(1111001,5802057,278379),
    (1111001,5802521,278367),(1111001,5802526,278367),(1111001,5802573,278366),(1111001,5802578,278366),
    (1111001,5807213,278253),(1111001,5807218,278253),(1111001,5807260,278252),(1111001,5807265,278252),
    (1111001,5807734,278240),(1111001,5807739,278240),(1111001,5807781,278239),(1111001,5807786,278239),
    (1111010,5859341,276992),(1111010,5859346,276992),(1111010,5859393,276991),(1111010,5859398,276991),
    (1111010,5859810,276981),(1111010,5859815,276981),(1111010,5859862,276980),(1111010,5859867,276980),
    (1111011,5802003,278381),(1111011,5802008,278381),(1111011,5802050,278380),(1111011,5802055,278380),
    (1111011,5802524,278368),(1111011,5802529,278368),(1111011,5802571,278367),(1111011,5802576,278367),
    (1111011,5854133,277118),(1111011,5854138,277118),(1111011,5854180,277117),(1111011,5854185,277117),
    (1111011,5854602,277107),(1111011,5854607,277107),(1111011,5854654,277106),(1111011,5854659,277105),
    (1111011,5859341,276993),(1111011,5859346,276992),(1111011,5859393,276991),(1111011,5859398,276991),
    (1111011,5859810,276981),(1111011,5859815,276981),(1111011,5859862,276980),(1111011,5859867,276980),
    (1111100,5380200,289051),(1111100,5380205,289051),(1111100,5380252,289049),(1111100,5380257,289049),
    (1111100,5380721,289037),(1111100,5380726,289037),(1111100,5380773,289036),(1111100,5380778,289035),
    (1111101,5380200,289051),(1111101,5380205,289051),(1111101,5380252,289049),(1111101,5380257,289049),
    (1111101,5380721,289037),(1111101,5380726,289037),(1111101,5380773,289036),(1111101,5380778,289036),
    (1111101,5385413,288914),(1111101,5385418,288914),(1111101,5385460,288913),(1111101,5385465,288913),
    (1111101,5385934,288900),(1111101,5385939,288900),(1111101,5385981,288899),(1111101,5385986,288899),
    (1111110,5338020,290163),(1111110,5338025,290163),(1111110,5338072,290162),(1111110,5338077,290162),
    (1111110,5338541,290150),(1111110,5338546,290149),(1111110,5338593,290148),(1111110,5338598,290148),
    (1111111,5333333,290288),(1111111,5333338,290287),(1111111,5333380,290286),(1111111,5333385,290286),
    (1111111,5333802,290275),(1111111,5333807,290275),(1111111,5333854,290274),(1111111,5333859,290274),
    (1111111,5338020,290163),(1111111,5338025,290163),(1111111,5338072,290162),(1111111,5338077,290162),
    (1111111,5338541,290150),(1111111,5338546,290150),(1111111,5338593,290148),(1111111,5338598,290148),
    (1111111,5380203,289052),(1111111,5380208,289052),(1111111,5380250,289051),(1111111,5380255,289051),
    (1111111,5380724,289038),(1111111,5380729,289038),(1111111,5380771,289037),(1111111,5380776,289037),
    (1111111,5807240,278266),(1111111,5807245,278266),(1111111,5807292,278265),(1111111,5807297,278265),
    (1111111,5807714,278255),(1111111,5807719,278255),(1111111,5807761,278254),(1111111,5807766,278254)]
  have pass : ∀ t ∈ (tab : List (ℕ × ℕ × ℕ)),
      let x := t.1
      let y := t.2.1
      let k := t.2.2
      let a := (75*x)^325147
      let b := (2*(y+1))^325147
      let c := (75*(9*x+1)*100000001)^325147
      let d := (18*y*100000000)^325147
      let s := k*70777%325147
      0 < k ∧ 115*b*10^(k-1) < 100*a ∧ c < d*10^(k+1) ∧
      (309703 ≤ s ∨ 100000000*c < (100000000+36*s)*(d*10^k) ∨
        100000000*(b*10^k) < (100000000-37*s)*a) := by
    unfold tab
    decide +kernel
  have cover : ∀ a ∈ ([1111,1001111,101111,1101111,11111,1011111,111111,1111111] : List ℕ), ∀ b ∈ ([1,1000001,100001,1100001,10001,1010001,110001,1110001] : List ℕ),
      let n := a*b%10000000
      n/10000%10 ≤ 1 ∧ n/100000%10 ≤ 1 ∧ n/1000000%10 ≤ 1 →
      ∀ i : Fin 8, let f := 15*(a+1)*(b+1)/16%1250000 + 1250000*i.val
        0 < rev f ∧ ∃ t ∈ tab, t.1=rev n ∧ t.2.1=rev f := by
    unfold rev tab
    decide +kernel
  subst u
  have c := cover p hp v hv hb ⟨m/1250000,by omega⟩
  dsimp only at c
  rw [← he,Nat.mod_add_div] at c
  obtain ⟨pos,t,ht,e,f⟩ := c
  refine ⟨pos,t.2.2,?_⟩
  have q := pass t ht
  dsimp only at q
  rw [e,f] at q
  exact q

set_option maxHeartbeats 1900000 in
lemma bridge (r i j x y k : ℕ) (hr : r < 309703) (pos : 0 < y)
    (l : 75*x*10^i < 2*(y+1)*(2^r*10^(j+1)))
    (h : 18*y*100000000*(2^r*10^(j+1)) < 75*(9*x+1)*100000001*10^i)
    (table :
      let a := (75*x)^325147
      let b := (2*(y+1))^325147
      let c := (75*(9*x+1)*100000001)^325147
      let d := (18*y*100000000)^325147
      let s := k*70777%325147
      0 < k ∧ 115*b*10^(k-1) < 100*a ∧ c < d*10^(k+1) ∧
      (309703 ≤ s ∨ 100000000*c < (100000000+36*s)*(d*10^k) ∨
        100000000*(b*10^k) < (100000000-37*s)*a)) : False := by
  have l' := Nat.pow_lt_pow_left l (by decide : 325147 ≠ 0)
  have h' := Nat.pow_lt_pow_left h (by decide : 325147 ≠ 0)
  rw [mul_pow, mul_pow (2*(y+1)), ← pow_mul, Nat.mul_comm i] at l'
  rw [mul_pow, mul_pow (75*(9*x+1)*100000001), ← pow_mul 10 i, Nat.mul_comm i] at h'
  obtain ⟨lo,hi⟩ := powerControl r (j+1)
  obtain ⟨hk,hl,hh,hq⟩ := table
  exact force r k _ _ _ _ _ _ _ hr (by positivity) (by positivity)
    hk hl hh hq l' h' lo hi ⟨_,i,rfl,rfl⟩

set_option maxHeartbeats 3100000 in
lemma smallCount (u m r b : ℕ) (hr : r < 309703) (base : 86 ≤ r)
    (all : ∀ d : ℕ, d ∣ u → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 1)
    (hm : Pal m) (eq : 4*m=15*b)
    (low : 100000000000000^r ≤ u) (lo : u ≤ 2^r*b)
    (hi : 100000000000000*(2^r*b) ≤ 100000000000000*u+r*(2^r*b))
    (factors : ∃ x y d : ℕ, u=x*y ∧ x%10000=1111 ∧ y%10000=1 ∧ x.Prime ∧
        (x+1)*(y+1)=4*b+20000000*d) :
    False := by
  have ub : 1000000 ≤ u :=
    le_trans (by decide : 1000000 ≤ 100000000000000^1)
      ((Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ r)).trans low)
  have bb : 1000000 ≤ b := by
    have v : 2^r*1000000 ≤ 100000000000000^r := by
      have key := Nat.pow_le_pow_right (by decide : 0<50000000000000) (by omega : 1 ≤ r)
      rw [show (100000000000000:ℕ)=2*50000000000000 by rfl,mul_pow]
      exact Nat.mul_le_mul_left _ (by omega)
    exact le_of_mul_le_mul_left (v.trans (low.trans lo)) (by positivity)
  have small : 100000000*(2^r*b) ≤ 100000001*u := by
    have n := Nat.mul_le_mul_right (2^r*b) hr.le
    omega
  obtain ⟨pal,bi⟩ := all _ dvd_rfl
  obtain ⟨p,v,d,e,hp,hv,_,dv⟩ := factors
  have pa := (patterns p (all p (by rw [e]; exact dvd_mul_right _ _)).2).1 hp
  have vb := (patterns v (all v (by rw [e]; exact dvd_mul_left _ _)).2).2.1 hv
  have e' : u%10000000=(p%10000000)*(v%10000000)%10000000 := by rw [e,Nat.mul_mod]
  have res := residues p v m d hp hv (by rw [dv]; linarith)
  obtain ⟨ypos,k,hk⟩ := powerTable _ _ _ _ pa vb e' (patterns u bi).2.2
    (Nat.mod_lt _ (by decide)) res
  obtain ⟨i,u1,_,u3⟩ := seven u ub pal
  obtain ⟨j,m1,m2,_⟩ := seven m (by omega) hm
  have u2 := u3 bi
  have link := Nat.mul_le_mul_left (2^r) eq.le
  have link' := Nat.mul_le_mul_left (2^r) eq.ge
  refine bridge r i j _ _ k hr ypos ?_ ?_ hk
  · rw [pow_succ]
    have n := Nat.mul_lt_mul_of_pos_left m2 (by positivity : 0 < 2^r)
    linarith only [n,u1,link',lo]
  · rw [pow_succ]
    have n := Nat.mul_le_mul_left (2^r) m1
    linarith only [n,u2,link,small]

/-- A special factor ending in 1111 forces the first nonzero digits
above the units of the other factors to be at least four places apart. -/
lemma block (n i : ℕ) (e : ∀ j : ℕ, n/10^j%10 ≤ 1) :
    n/10^i%10000 ∈ ([0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111] : List ℕ) := by
  have a := e i
  have b := e (i+1)
  have c := e (i+2)
  have d := e (i+3)
  rw [pow_add,← Nat.div_div_eq_div_mul] at b c d
  norm_num at b c d
  generalize n/10^i = u at *
  have ha : u%10=0 ∨ u%10=1 := by omega
  have hb : u/10%10=0 ∨ u/10%10=1 := by omega
  have hc : u/100%10=0 ∨ u/100%10=1 := by omega
  have hd : u/1000%10=0 ∨ u/1000%10=1 := by omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    rcases hc with hc|hc <;> rcases hd with hd|hd <;> omega

set_option maxHeartbeats 3500000 in
lemma apart (p q v i : ℕ) (hi : 4 ≤ i) (hp : p%10000=1111)
    (hq : q%10^i=1) (hv : v%10^i=1)
    (e : q%10^(i+1)≠1)
    (bp : ∀ j : ℕ, p/10^j%10 ≤ 1)
    (bq : ∀ j : ℕ, q/10^j%10 ≤ 1)
    (bv : ∀ j : ℕ, v/10^j%10 ≤ 1)
    (bw : ∀ j : ℕ, p*(q*v)/10^j%10 ≤ 1) :
    v%10^(i+4)=1 := by
  let S : List ℕ := [0,1,10,11,100,101,110,111,1000,1001,1010,1011,1100,1101,1110,1111]
  have check : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      x%10 ≠ 0 → (z+1111*(x+y))%10000 ∈ S → y=0 := by
    unfold S
    decide +kernel
  let D := 10^i
  have d : 0<D := by unfold D; positivity
  have dm : D%10000=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 10 hi)
  have q0 : q=1+D*(q/D) := by
    have := Nat.mod_add_div q D
    rw [show q%D=1 from hq] at this
    exact this.symm
  have v0 : v=1+D*(v/D) := by
    have := Nat.mod_add_div v D
    rw [show v%D=1 from hv] at this
    exact this.symm
  have neq : q/D%10000%10 ≠ 0 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 10 ∣ 10000)]
    rw [Nat.mod_pow_succ,hq] at e
    intro h
    change q/10^i%10=0 at h
    simp [h] at e
  have eq : p*(q*v)/D = p/D + p*(q/D+v/D+D*(q/D)*(v/D)) := by
    have t : p*(q*v)=p+D*(p*(q/D+v/D+D*(q/D)*(v/D))) := by
      conv_lhs => rw [q0,v0]
      ring
    rw [t,Nat.add_mul_div_left _ _ d]
  have em : p*(q*v)/D%10000 =
      (p/D%10000+1111*(q/D%10000+v/D%10000))%10000 := by
    rw [eq]
    simp only [Nat.add_mod, Nat.mul_mod, hp, dm, zero_mul, Nat.mod_mod]
    simp
  have t : p*(q*v)/D%10000 ∈ S := block _ i bw
  rw [em] at t
  have r := check _ (block _ i bq) _ (block _ i bv) _ (block _ i bp) neq t
  change v/10^i%10000=0 at r
  rw [pow_add, Nat.mod_mul]
  change v%10^i+10^i*(v/10^i%10000)=1
  rw [hv,r]
  simp

/- Pick the prime with the earliest digit above its units digit.
Each removal raises the threshold on the remaining primes by four. -/
set_option maxHeartbeats 3000000 in
lemma lengthBound (p v : ℕ) (hp : p%10000=1111) (ov : Odd v)
    (all : ∀ d : ℕ, d ∣ p*v → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 1)
    (r m : ℕ) (hc : v.divisors.card=2^r) (hm : 4 ≤ m)
    (first : ∀ q : ℕ, q.Prime → q ∣ v → q%10^m=1) :
    10^(m*r+2*r*(r-1)) ≤ v := by
  classical
  induction r generalizing v m with
  | zero =>
    rw [Nat.odd_iff] at ov
    simpa using (show 1 ≤ v by omega)
  | succ r ih =>
    have ex : ∃ t : ℕ, ∃ q : ℕ, q.Prime ∧ q ∣ v ∧ q%10^(m+t+1)≠1 := by
      have nv : v ≠ 1 := by
        intro h
        rw [h] at hc
        have := Nat.one_lt_two_pow (Nat.succ_ne_zero r)
        simp at hc
        omega
      obtain ⟨q,hq,dq⟩ := Nat.exists_prime_and_dvd nv
      refine ⟨q,q,hq,dq,?_⟩
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (by omega : q ≤ m+q+1)
        (Nat.lt_pow_self (by decide : 1<10)))]
      exact hq.ne_one
    let t := Nat.find ex
    let i := m+t
    obtain ⟨q,hq,dq,nq⟩ := Nat.find_spec ex
    have prior (s : ℕ) (hs : s.Prime) (dv : s ∣ v) : s%10^i=1 := by
      by_cases ht : t=0
      · rw [show i=m by unfold i; omega]
        exact first s hs dv
      have e : m+(t-1)+1=i := by unfold i;omega
      rw [← e]
      exact not_not.mp fun h => Nat.find_min ex (show t-1<t by omega) ⟨s,hs,dv,h⟩
    obtain ⟨w,eq⟩ := dq
    have dv : q ∣ v := ⟨w,eq⟩
    have dw : w ∣ v := eq.symm ▸ dvd_mul_left w q
    have lim (d : ℕ) (hd : d ∣ v) := (all d (dvd_mul_of_dvd_right hd p)).2
    have qt := prior q hq dv
    have co : q.Coprime w := by
      apply hq.coprime_iff_not_dvd.mpr
      intro dd
      apply cap q 1 hq.one_lt (ov.of_dvd_nat dv) (by decide)
      intro n h
      exact lim _ ((pow_dvd_pow q h).trans
        (show q^2 ∣ v by rw [eq,pow_two];exact Nat.mul_dvd_mul_left q dd))
    have cw : w.divisors.card=2^r := by
      rw [eq,co.card_divisors_mul,hq.divisors,pow_succ'] at hc
      simpa [Ne.symm hq.ne_one] using hc
    have fw (s : ℕ) (hs : s.Prime) (ds : s ∣ w) : s%10^(m+4)=1 := by
      have hw : q*s ∣ v := by rw [eq]; exact Nat.mul_dvd_mul_left q ds
      have hv := ds.trans dw
      have ap := apart p q s i (by unfold i; omega) hp qt (prior s hs hv) nq
        (all p (dvd_mul_right _ _)).2 (lim q dv) (lim s hv)
        (all _ (Nat.mul_dvd_mul_left p hw)).2
      have dd : 10^(m+4) ∣ 10^(i+4) := pow_dvd_pow 10 (by unfold i; omega)
      rw [← Nat.mod_mod_of_dvd s dd,ap,Nat.mod_eq_of_lt (Nat.one_lt_pow
        (by omega : m+4≠0) (by decide : 1<10))]
    have lower := ih w (ov.of_dvd_nat dw)
      (fun d hd => all d (hd.trans (Nat.mul_dvd_mul_left p dw))) (m+4) cw (by omega) fw
    have ql : 10^m ≤ q := by
      by_contra! h
      have s := first q hq dv
      rw [Nat.mod_eq_of_lt h] at s
      exact hq.ne_one s
    have ee : m*(r+1)+2*(r+1)*(r+1-1) = m+((m+4)*r+2*r*(r-1)) := by
      cases r <;> simp; ring
    rw [eq,ee,pow_add]
    exact Nat.mul_le_mul ql lower

/-- The prime ending in 1111 is at most its cofactor. -/
def H1 : Prop :=
  ∀ p v r b : ℕ, p.Prime → p%10000=1111 → 100000000000000 ≤ p →
    p ≤ v → v%10000=1 → 309702 ≤ r → 10^(2*r*(r+1)) ≤ v →
    v.divisors.card=2^r → (∑ d ∈ v.divisors,d)=2^r*b →
    2*b%10000000=(v+1)%10000000 →
    (∀ d : ℕ, d ∣ p*v → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 1) →
    ¬ Pal (15*((p+1)/8)*b)

/-- The prime ending in 1111 exceeds the product of all the other primes. -/
def H2 : Prop :=
  ∀ p v r b : ℕ, p.Prime → p%10000=1111 → 100000000000000 ≤ p →
    v < p → v%10000=1 → 309702 ≤ r → 10^(2*r*(r+1)) ≤ v →
    v.divisors.card=2^r → (∑ d ∈ v.divisors,d)=2^r*b →
    2*b%10000000=(v+1)%10000000 →
    (∀ d : ℕ, d ∣ p*v → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 1) →
    ¬ Pal (15*((p+1)/8)*b)

set_option maxHeartbeats 3300000 in
theorem decomposition (u r m : ℕ) (base : 86 ≤ r) (ou : Odd u)
    (count : u.divisors.card=2^r) (last : m%1250=835)
    (all : ∀ d : ℕ, d ∣ u → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 1)
    (total : 4*2^r*m=15*(∑ d ∈ u.divisors,d)) (hm : Pal m) :
    309703 ≤ r ∧ ∃ p v s c : ℕ, u=p*v ∧ r=s+1 ∧ p.Prime ∧
      p%10000=1111 ∧ 100000000000000 ≤ p ∧ v%10000=1 ∧ 309702 ≤ s ∧
      10^(2*s*(s+1)) ≤ v ∧ v.divisors.card=2^s ∧ (∑ d ∈ v.divisors,d)=2^s*c ∧
      2*c%10000000=(v+1)%10000000 ∧ m=15*((p+1)/8)*c := by
  obtain ⟨r',b,hc,hs,_,_,he,bd⟩ := book u ou all
  have re := (Nat.pow_right_inj (by decide : 1<2)).mp (hc.symm.trans count)
  subst r'
  rw [hs] at total
  have eq : 4*m=15*b := by
    apply mul_left_cancel₀ (by positivity : (2:ℕ)^r ≠ 0)
    linarith only [total]
  have mark : 4 ∣ b ∧ ¬8 ∣ b := by omega
  obtain ⟨low,lo,hi⟩ := bd (Or.inr mark)
  have large : 309703 ≤ r := by
    by_contra! hr
    exact smallCount u m r b hr base all hm eq low lo hi (he mark)
  obtain ⟨p,v,_,rfl,hp,hv,pr,_⟩ := he mark
  have ov := ou.of_dvd_nat (dvd_mul_left v p)
  have av : ∀ d : ℕ, d ∣ v → Pal d ∧ ∀ i : ℕ, d/10^i%10 ≤ 1 :=
    fun d h => all d (dvd_mul_of_dvd_right h p)
  obtain ⟨pal,ap⟩ := all p (dvd_mul_right _ _)
  have big := primeBound p pr pal ap (Or.inr hp)
  have co : p.Coprime v := by
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    apply cap p 1 pr.one_lt (ou.of_dvd_nat (dvd_mul_right p v)) (by decide)
    intro n h
    exact (all _ ((pow_dvd_pow p h).trans
      (show p^2 ∣ p*v by rw [pow_two]; exact Nat.mul_dvd_mul_left p dv))).2
  obtain ⟨s,c,cc,cs,_,li,_,_⟩ := book v ov av
  have rt : r=s+1 := by
    apply (Nat.pow_right_inj (by decide : 1<2)).mp
    rw [← count,co.card_divisors_mul,pr.divisors,cc,pow_succ']
    simp [Ne.symm pr.ne_one]
  subst r
  have start (q : ℕ) (_ : q.Prime) (dv : q ∣ v) : q%10^4=1 := by
    obtain ⟨w,rfl⟩ := dv
    exact ((lowFactors q w (ov.of_dvd_nat (dvd_mul_right _ _))
      (ov.of_dvd_nat (dvd_mul_left _ _)) (av _ (dvd_mul_right _ _)).2
      (av _ (dvd_mul_left _ _)).2 (av _ dvd_rfl).2).1 hv).1
  have len : 10^(2*s*(s+1)) ≤ v := by
    have e : 4*s+2*s*(s-1)=2*s*(s+1) := by cases s <;> simp; ring
    rw [← e]
    exact lengthBound p v hp ov all s 4 cc le_rfl start
  have modv : 2*c%10000000=(v+1)%10000000 := by
    obtain ⟨d,h⟩ := li hv
    omega
  have val : m=15*((p+1)/8)*c := by
    have h := hs
    rw [co.sum_divisors_mul,pr.divisors,cs,
      sum_pair (Ne.symm pr.ne_one),pow_succ'] at h
    have em : p+1=8*((p+1)/8) := by omega
    rw [Nat.add_comm 1 p,em] at h
    have z : b=4*((p+1)/8)*c := by
      apply mul_left_cancel₀ (by positivity : (2:ℕ)^s*2 ≠ 0)
      linarith only [h]
    linarith only [eq,z]
  exact ⟨large,p,v,s,c,rfl,rfl,pr,hp,big,hv,by omega,len,cc,cs,modv,val⟩

theorem main : H1 → H2 → OMA.R_oeis_a326929_R1_H2_R1.H3 := by
  intro h1 h2 u r m base _ ou _ count _ last all total hm
  obtain ⟨_,p,v,s,c,rfl,_,pr,hp,big,hv,hs,len,cc,cs,modv,val⟩ :=
    decomposition u r m base ou count last all total hm
  rw [val] at hm
  rcases le_or_gt p v with h|h
  · exact h1 p v s c pr hp big h hv hs len cc cs modv all hm
  · exact h2 p v s c pr hp big h hv hs len cc cs modv all hm

end OMA.R_oeis_a326929_R1_H2_R1_H3_R1
