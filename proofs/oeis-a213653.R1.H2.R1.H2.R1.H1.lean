import OMAReductions.R_oeis_a213653_R1_H2_R1_H2_R1

-- Step oeis-a213653.R1.H2.R1.H2.R1.H1
-- Credit: @charlesbreeze
-- Credit: @JeremyDevs for the statement, Robert G. Wilson v and M. F. Hasler.
-- Source: https://oeis.org/A213653
-- Credit: @intellicoins1 for the decimal frontier, drawing on the observations
-- of @DomTheDeveloper (desk note 558777) and @bepolabs (desk note 459121).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/141069
-- Credit: @walterreade for the two interval splits.
-- Source: https://lefttosolve.com/r/142980
-- Source: https://lefttosolve.com/r/156909
-- Credit: @ddanila for the lower interval's verifier and two-position test.
-- Source: https://lefttosolve.com/r/149114
-- Credit: @survexman, @Pampasgras, @Alienchisel
-- Source: https://github.com/ddanila/lefttosolve/blob/0d972d4b2a526e049c7d499b66571f38fb73f92d/proofs/oeis-a241100.R1.H1.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
-- Credit: GPT-6 for the new table, witness search, certificate conversion and integration.

/-!
For 300 < k ≤ 600 there are 600 cutoffs. The table excludes all but
three using a divisor or a Fermat witness. For each of the remaining
cutoffs, two positions give three times a prime. PARI/GP supplied
elliptic curve certificates. After multiplying by the cofactor, scale
(x,y) by ((x/y)^2,(x/y)^3) so the two coordinates coincide. The kernel
checks each resulting link, including the final small primes.
-/

namespace DecInterval.SemiprimeCert

/-- Modular exponentiation `acc * b ^ e % m` by repeated squaring, with fuel. -/
def powMod (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc % m
  | fuel + 1, b, e, acc =>
    match e == 0 with
    | true => acc % m
    | false =>
      powMod m fuel (b * b % m) (e / 2)
        (match e % 2 == 1 with | true => acc * b % m | false => acc)

theorem powMod_eq (m : ℕ) : ∀ fuel b e acc, e < 2 ^ fuel →
    powMod m fuel b e acc = acc * b ^ e % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this; simp [powMod]
  | succ f ih =>
    intro b e acc he
    by_cases h0 : e = 0
    · subst h0; simp [powMod]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne h0
      simp only [powMod, hbeq0]
      rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
      have he' : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      have hsq : (b * b % m) ^ (e / 2) ≡ (b * b) ^ (e / 2) [MOD m] := (Nat.mod_modEq _ _).pow _
      rw [he']
      by_cases h1 : e % 2 = 1
      · simp only [h1, pow_one, beq_self_eq_true]
        have := ((Nat.mod_modEq (acc * b) m).mul hsq)
        calc acc * b % m * (b * b % m) ^ (e / 2) % m = acc * b * (b * b) ^ (e / 2) % m := this
          _ = acc * ((b * b) ^ (e / 2) * b) % m := by ring_nf
      · have h1' : e % 2 = 0 := by omega
        simp only [h1', pow_zero, mul_one]
        exact (Nat.ModEq.refl acc).mul hsq

/-- Product of the prime powers `f ^ e` of a factor list. -/
def prodF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | x :: r => x.1 ^ x.2 * prodF r

/-- Each prime power is coprime to the product of the later ones. -/
def copChain : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: r => (Nat.gcd (x.1 ^ x.2) (prodF r) == 1) && copChain r

theorem pow_dvd_prodF : ∀ fs : List (ℕ × ℕ), ∀ x ∈ fs, x.1 ^ x.2 ∣ prodF fs
  | [], _, hx => absurd hx List.not_mem_nil
  | y :: r, x, hx => by
    simp only [prodF]
    rcases List.mem_cons.1 hx with rfl | h
    · exact dvd_mul_right _ _
    · exact (pow_dvd_prodF r x h).mul_left _

theorem prodF_dvd (m : ℕ) : ∀ fs : List (ℕ × ℕ), copChain fs = true →
    (∀ x ∈ fs, x.1 ^ x.2 ∣ m) → prodF fs ∣ m
  | [], _, _ => one_dvd _
  | x :: r, h, hd => by
    simp only [copChain, Bool.and_eq_true, beq_iff_eq] at h
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd h.1 (hd x List.mem_cons_self)
      (prodF_dvd m r h.2 (fun y hy => hd y (List.mem_cons_of_mem _ hy)))

/-- Pocklington's test: `F = prodF fs` divides `p - 1`, `F ^ 2 > p`, `a ^ (p - 1) ≡ 1`, and
`a ^ ((p - 1) / f) - 1` is coprime to `p` for each prime `f` of `fs`. -/
def pockOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  let F := prodF fs
  Nat.ble 3 p && Nat.blt p (2 ^ 1024) && ((p - 1) % F == 0) &&
    Nat.blt p (F * F) && (powMod p 1024 a (p - 1) 1 == 1) && copChain fs &&
    fs.all (fun x => Nat.gcd (powMod p 1024 a ((p - 1) / x.1) 1 + p - 1) p == 1)

theorem pock_sound (p a : ℕ) (fs : List (ℕ × ℕ)) (h : pockOK p a fs = true)
    (hfs : ∀ x ∈ fs, x.1.Prime) : p.Prime := by
  simp only [pockOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, beq_iff_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h3, hbig⟩, hdiv⟩, hsq⟩, hpow⟩, hcop⟩, hall⟩ := h
  have hpm : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 = a ^ k % p := fun k hk => by
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
  by_contra hnp
  have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hqp : p.minFac ∣ p := Nat.minFac_dvd p
  have hsq' : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have : Fact p.minFac.Prime := ⟨hq⟩
  have hmodq : ∀ k, k ≤ p - 1 → powMod p 1024 a k 1 ≡ a ^ k [MOD p.minFac] := fun k hk => by
    rw [hpm k hk]; exact (Nat.mod_modEq _ _).of_dvd hqp
  have hapow : (a : ZMod p.minFac) ^ (p - 1) = 1 := by
    have h1 : a ^ (p - 1) ≡ 1 [MOD p.minFac] := (hmodq _ le_rfl).symm.trans (by rw [hpow])
    have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).2 h1
    push_cast at h2
    exact h2
  have hne : (a : ZMod p.minFac) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hapow; exact zero_ne_one hapow
  have hoq : orderOf (a : ZMod p.minFac) ∣ p.minFac - 1 := ZMod.orderOf_dvd_card_sub_one hne
  have hop : orderOf (a : ZMod p.minFac) ∣ p - 1 := orderOf_dvd_of_pow_eq_one hapow
  have key : ∀ x ∈ fs, x.1 ^ x.2 ∣ p.minFac - 1 := by
    intro x hx
    have hg := hall x hx
    obtain ⟨t, ht⟩ := hop
    have hnd : ¬ x.1 ∣ t := by
      rintro ⟨s, rfl⟩
      have hdivk : (p - 1) / x.1 = orderOf (a : ZMod p.minFac) * s := by
        rw [ht, show orderOf (a : ZMod p.minFac) * (x.1 * s) =
          (orderOf (a : ZMod p.minFac) * s) * x.1 by ring, Nat.mul_div_cancel _ (hfs x hx).pos]
      have hone : (a : ZMod p.minFac) ^ ((p - 1) / x.1) = 1 := by
        rw [hdivk, pow_mul, pow_orderOf_eq_one, one_pow]
      have h1 : a ^ ((p - 1) / x.1) ≡ 1 [MOD p.minFac] := by
        have hone' : ((a ^ ((p - 1) / x.1) : ℕ) : ZMod p.minFac) = ((1 : ℕ) : ZMod p.minFac) := by
          push_cast; exact hone
        exact (ZMod.natCast_eq_natCast_iff _ _ _).1 hone'
      have h2 := (hmodq _ (Nat.div_le_self _ _)).trans h1
      have h3 : powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 ≡ 0 [MOD p.minFac] := by
        apply Nat.ModEq.add_right_cancel' 1
        rw [show powMod p 1024 a ((p - 1) / x.1) 1 + p - 1 + 1 =
          powMod p 1024 a ((p - 1) / x.1) 1 + p by omega]
        calc powMod p 1024 a ((p - 1) / x.1) 1 + p ≡ 1 + 0 [MOD p.minFac] :=
              h2.add ((Nat.modEq_zero_iff_dvd).2 hqp)
          _ = 0 + 1 := by ring
      have h4 := Nat.dvd_gcd ((Nat.modEq_zero_iff_dvd).1 h3) hqp
      rw [hg] at h4
      exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
    have hcopt : Nat.Coprime (x.1 ^ x.2) t :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd (hfs x hx)).2 hnd)
    have h1 : x.1 ^ x.2 ∣ orderOf (a : ZMod p.minFac) * t :=
      ht ▸ (pow_dvd_prodF fs x hx).trans (Nat.dvd_of_mod_eq_zero hdiv)
    exact (hcopt.dvd_of_dvd_mul_right h1).trans hoq
  have hFq : prodF fs ∣ p.minFac - 1 := prodF_dvd _ fs hcop key
  have hFle : prodF fs ≤ p.minFac - 1 := Nat.le_of_dvd (by have := hq.two_le; omega) hFq
  have hm := Nat.mul_le_mul hFle hFle
  have h2 := hq.two_le
  have : (p.minFac - 1) * (p.minFac - 1) < p.minFac ^ 2 := by
    rw [pow_two]; exact Nat.mul_lt_mul'' (by omega) (by omega)
  omega

/-- Check that `p` has no odd divisor `≥ d` up to `√p`, with fuel. -/
def oddNoDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    match Nat.blt p (d * d) with
    | true => true
    | false =>
      match p % d == 0 with
      | true => false
      | false => oddNoDiv p fuel (d + 2)

theorem oddNoDiv_sound (p : ℕ) : ∀ fuel d, oddNoDiv p fuel d = true →
    ∀ k, d ≤ k → k * k ≤ p → k % 2 = 1 → d % 2 = 1 → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [oddNoDiv] at h
  | succ f ih =>
    intro d h k hdk hk2 hkodd hdodd hdvd
    simp only [oddNoDiv] at h
    by_cases hlt : p < d * d
    · have : d * d ≤ k * k := Nat.mul_le_mul hdk hdk
      omega
    · have hblt : Nat.blt p (d * d) = false := by
        cases hb : Nat.blt p (d * d)
        · rfl
        · rw [Nat.blt_eq] at hb; exact absurd hb hlt
      simp only [hblt] at h
      by_cases hmod : p % d = 0
      · have hbeq : (p % d == 0) = true := beq_iff_eq.2 hmod
        simp [hbeq] at h
      · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
        simp only [hbeq] at h
        have hkne : k ≠ d := by
          intro heq; subst heq
          exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        exact ih (d + 2) h k (by omega) hk2 hkodd (by omega) hdvd

/-- Small primes by short-circuiting odd trial division (covers all `p < 10 ^ 6`). -/
def smallOK (p : ℕ) : Bool :=
  (p == 2) || (Nat.ble 3 p && (p % 2 != 0) && oddNoDiv p 505 3)

theorem small_sound (p : ℕ) (h : smallOK p = true) : p.Prime := by
  simp only [smallOK, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Nat.ble_eq, bne_iff_ne, ne_eq] at h
  rcases h with rfl | ⟨⟨h3, hodd⟩, hnd⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hq : p.minFac.Prime := Nat.minFac_prime (by omega)
    have hqp : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac * p.minFac ≤ p := by
      simpa [pow_two] using Nat.minFac_sq_le_self (by omega) hnp
    have hqne2 : p.minFac ≠ 2 := by
      intro h2; rw [h2] at hqp
      exact hodd (Nat.mod_eq_zero_of_dvd hqp)
    have hq3 : 3 ≤ p.minFac := by have := hq.two_le; omega
    have hqodd : p.minFac % 2 = 1 := by
      rcases Nat.Prime.eq_two_or_odd hq with h2 | ho
      · exact absurd h2 hqne2
      · exact ho
    exact oddNoDiv_sound p 505 3 hnd p.minFac hq3 hsq hqodd rfl hqp

/-- Entries checked in order; every factor is a small prime or an earlier entry (`acc`). -/
def seqOK : List (ℕ × ℕ × List (ℕ × ℕ)) → List ℕ → Bool
  | [], _ => true
  | x :: r, acc => pockOK x.1 x.2.1 x.2.2 && x.2.2.all (fun f => smallOK f.1 || acc.contains f.1) &&
      seqOK r (x.1 :: acc)

theorem seq_sound : ∀ (L : List (ℕ × ℕ × List (ℕ × ℕ))) (acc : List ℕ), seqOK L acc = true →
    (∀ p ∈ acc, p.Prime) → ∀ x ∈ L, x.1.Prime
  | [], _, _, _ => fun _ hx => absurd hx List.not_mem_nil
  | x :: r, acc, h, hacc => by
    simp only [seqOK, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      List.contains_iff_mem] at h
    obtain ⟨⟨hp, hfs⟩, hr⟩ := h
    have hx : x.1.Prime := pock_sound _ _ _ hp (fun f hf => (hfs f hf).elim (small_sound _) (hacc _))
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · exact hx
    · exact seq_sound r (x.1 :: acc) hr (fun p hp => (List.mem_cons.1 hp).elim (· ▸ hx) (hacc p)) y hy

end DecInterval.SemiprimeCert

namespace DecInterval.MO239499


open WeierstrassCurve

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private abbrev RawPoint (N : ℕ) := Option (ZMod N × ZMod N)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def shortCurve {N : ℕ} (a b : ZMod N) : WeierstrassCurve.Affine (ZMod N) :=
  ⟨0, 0, 0, a, b⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def coordinates {p : ℕ} {W : WeierstrassCurve.Affine (ZMod p)} :
    W.Point → RawPoint p
  | .zero => none
  | .some x y _ => some (x, y)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def reducePoint {N p : ℕ} (f : ZMod N →+* ZMod p) (P : RawPoint N) : RawPoint p :=
  P.map fun v => (f v.1, f v.2)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def affineResult {N : ℕ} (x u y t : ZMod N) : RawPoint N :=
  let z := t ^ 2 - x - u
  some (z, -(t * (z - x) + y))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedStep {N : ℕ} (x u y num den : ZMod N) : Option (RawPoint N) :=
  if den.val.Coprime N then some (affineResult x u y (num * den⁻¹)) else none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedAdd {N : ℕ} (a : ZMod N) :
    RawPoint N → RawPoint N → Option (RawPoint N)
  | none, Q => some Q
  | P, none => some P
  | some (x, y), some (u, v) =>
    if x = u then
      if y = -v then some none
      else if y = v then checkedStep x u y (3 * x ^ 2 + a) (2 * y)
      else none
    else checkedStep x u y (y - v) (x - u)

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem inverse_reduces {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {z : ZMod N} (hc : z.val.Coprime N) :
    f z ≠ 0 ∧ f z⁻¹ = (f z)⁻¹ := by
  have hmul : z * z⁻¹ = 1 := by
    rw [← ZMod.natCast_zmod_val z]
    exact ZMod.coe_mul_inv_eq_one z.val hc
  have hm : f z * f z⁻¹ = 1 := by
    simpa only [map_mul, map_one] using congrArg f hmul
  have hn : f z ≠ 0 := by
    intro h
    rw [h, zero_mul] at hm
    exact zero_ne_one hm
  exact ⟨hn, mul_left_cancel₀ hn (hm.trans (mul_inv_cancel₀ hn).symm)⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem affineResult_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b x u y v num den : ZMod N}
    (hP : (shortCurve (f a) (f b)).Nonsingular (f x) (f y))
    (hQ : (shortCurve (f a) (f b)).Nonsingular (f u) (f v))
    (hc : den.val.Coprime N)
    (hxy : ¬ (f x = f u ∧ f y = (shortCurve (f a) (f b)).negY (f u) (f v)))
    (hs : (shortCurve (f a) (f b)).slope (f x) (f u) (f y) (f v) =
      f num / f den) :
    coordinates (Affine.Point.some _ _ hP + Affine.Point.some _ _ hQ) =
      reducePoint f (affineResult x u y (num * den⁻¹)) := by
  rw [Affine.Point.add_some hxy]
  simp only [coordinates, Affine.addY, Affine.negAddY, Affine.addX, Affine.negY]
  rw [hs]
  simp [reducePoint, affineResult, shortCurve, div_eq_mul_inv, (inverse_reduces f hc).2]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedAdd_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N}
    {U V R : RawPoint N} (P Q : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P = reducePoint f U) (hQ : coordinates Q = reducePoint f V)
    (hc : checkedAdd a U V = some R) :
    coordinates (P + Q) = reducePoint f R := by
  rcases U with _ | ⟨x, y⟩
  · have : P = 0 := by cases P <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst P
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hQ
  rcases V with _ | ⟨u, v⟩
  · have : Q = 0 := by cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
    subst Q
    simp only [checkedAdd, Option.some.injEq] at hc
    simpa [hc] using hP
  cases P with
  | zero => simp [coordinates, reducePoint] at hP
  | some x' y' hx' =>
    cases Q with
    | zero => simp [coordinates, reducePoint] at hQ
    | some u' v' hu' =>
      simp only [coordinates, reducePoint, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hP hQ
      rcases hP with ⟨rfl, rfl⟩
      rcases hQ with ⟨rfl, rfl⟩
      by_cases hx : x = u
      · subst u
        by_cases hy : y = -v
        · subst y
          simp [checkedAdd] at hc
          subst R
          rw [Affine.Point.add_of_Y_eq rfl (by simp [Affine.negY, shortCurve])]
          rfl
        · by_cases hev : y = v
          · subst v
            by_cases hden : (2 * y).val.Coprime N
            · simp only [checkedAdd, if_true, if_neg hy, checkedStep, if_pos hden,
                Option.some.injEq] at hc
              subst R
              have hd := (inverse_reduces f hden).1
              have hyy : f y ≠ (shortCurve (f a) (f b)).negY (f x) (f y) := by
                intro he
                apply hd
                simp [shortCurve, Affine.negY] at he
                rw [map_mul, map_ofNat]
                linear_combination he
              apply affineResult_correct f hx' hu' hden (fun hh => hyy hh.2)
              rw [Affine.slope_of_Y_ne rfl hyy]
              simp [shortCurve, Affine.negY, sub_eq_add_neg, two_mul, map_ofNat]
            · simp [checkedAdd, hy, checkedStep, hden] at hc
          · simp [checkedAdd, hy, hev] at hc
      · by_cases hden : (x - u).val.Coprime N
        · simp only [checkedAdd, if_neg hx, checkedStep, if_pos hden, Option.some.injEq] at hc
          subst R
          have hd := (inverse_reduces f hden).1
          have hxx : f x ≠ f u := by
            intro he
            apply hd
            rw [map_sub, he, sub_self]
          exact affineResult_correct f hx' hu' hden (fun hh => hxx hh.1)
            (by rw [Affine.slope_of_X_ne hxx, map_sub, map_sub])
        · simp [checkedAdd, hx, checkedStep, hden] at hc

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def checkedMul {N : ℕ} (a : ZMod N) (P : RawPoint N) (n : ℕ) :
    Option (RawPoint N) :=
  Nat.binaryRec (some none) (fun bit _ R => do
    let Q ← R
    let T ← checkedAdd a Q Q
    if bit then checkedAdd a T P else some T) n

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem checkedMul_correct {N p : ℕ} [NeZero N] [Fact p.Prime]
    (f : ZMod N →+* ZMod p) {a b : ZMod N} {P : RawPoint N}
    (P' : (shortCurve (f a) (f b)).Point)
    (hP : coordinates P' = reducePoint f P) (n : ℕ) :
    ∀ {R}, checkedMul a P n = some R → coordinates (n • P') = reducePoint f R := by
  induction n using Nat.binaryRec with
  | zero =>
    intro R h
    simp only [checkedMul, Nat.binaryRec_zero, Option.some.injEq] at h
    subst R
    rw [zero_nsmul]
    rfl
  | bit bit n ih =>
    intro R h
    rw [checkedMul, Nat.binaryRec_eq bit n (Or.inl rfl)] at h
    change (do
      let Q ← checkedMul a P n
      let T ← checkedAdd a Q Q
      if bit then checkedAdd a T P else some T) = some R at h
    cases hQ : checkedMul a P n with
    | none => simp [hQ] at h
    | some Q =>
      have hQ' := ih hQ
      cases hT : checkedAdd a Q Q with
      | none => simp [hQ, hT] at h
      | some T =>
        have hT' := checkedAdd_correct f (n • P') (n • P') hQ' hQ' hT
        cases bit
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          subst R
          simpa only [Nat.bit_false, two_mul, add_nsmul] using hT'
        · simp [hQ, hT, Bind.bind, Option.bind] at h
          have hR := checkedAdd_correct f (n • P' + n • P') P' hT' hP h
          simpa only [Nat.bit_true, two_mul, add_nsmul, one_nsmul] using hR

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private def pointTag {p : ℕ} (a b : ZMod p) :
    (shortCurve a b).Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
private theorem pointTag_injective {p : ℕ} [Fact p.Prime] (a b : ZMod p) :
    Function.Injective (pointTag a b) := by
  intro P Q h
  rcases P with _ | ⟨x, y, hy⟩ <;> rcases Q with _ | ⟨u, v, hv⟩
  · rfl
  · simp [pointTag] at h
  · simp [pointTag] at h
  simp only [pointTag, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, hb⟩ := h
  rcases Affine.Y_eq_of_X_eq hy.1 hv.1 rfl with e | e
  · subst v
    rfl
  · have hn : y = -v := by simpa [shortCurve, Affine.negY] using e
    rw [hn, neg_neg] at hb
    have hi : (-v).val ≤ v.val ↔ v.val ≤ (-v).val := by
      simpa only [decide_eq_decide] using hb
    have hvv : -v = v := ZMod.val_injective p (by omega)
    simp only [Affine.Point.some.injEq]
    exact ⟨trivial, hn.trans hvv⟩

structure Triple (N : ℕ) where
  x : ZMod N
  y : ZMod N
  z : ZMod N

variable {N : ℕ}

/-- Homogeneous coordinates for the usual affine slope formula. -/
def slopeStep (P : Triple N) (u s t : ZMod N) : Triple N :=
  let t₂ := t * t
  let w := s * s * P.z - (P.x + u) * t₂
  ⟨t * w, s * (P.x * t₂ - w) - P.y * t * t₂, P.z * t * t₂⟩

def twice (a : ZMod N) (P : Triple N) : Triple N :=
  slopeStep P P.x (3 * P.x * P.x + a * P.z * P.z) (2 * P.y * P.z)

def plusBase (v : ZMod N) (P : Triple N) : Triple N :=
  slopeStep P (v * P.z) (P.y - v * P.z) (P.x - v * P.z)

def partialPoint (a v : ZMod N) : ℕ → ℕ → Triple N
  | 0, _ => ⟨0, 0, 0⟩
  | t+1, n =>
    if n = 1 then ⟨v,v,1⟩ else
      let U := twice a (partialPoint a v t (n / 2))
      if n % 2 = 0 then U else plusBase v U

def lastTest (N q A V : ℕ) : Bool :=
  let a : ZMod N := A
  let v : ZMod N := V
  let P := twice a (partialPoint a v (q.log2 + 1) (q / 2))
  (P.z.val.gcd N == 1) && (P.x == v * P.z) && (P.y == -(v * P.z))

variable {p : ℕ} [Fact p.Prime]

private def readPoint (f : ZMod N →+* ZMod p) (P : Triple N) : RawPoint p :=
  some (f P.x / f P.z, f P.y / f P.z)

private theorem readSlope (f : ZMod N →+* ZMod p) (P : Triple N) (u s t : ZMod N)
    (hz : f P.z ≠ 0) (ht : f t ≠ 0) :
    affineResult (f P.x / f P.z) (f u / f P.z) (f P.y / f P.z) (f s / f t) =
      readPoint f (slopeStep P u s t) := by
  simp only [affineResult, readPoint, slopeStep, map_mul, map_add, map_sub,
    Option.some.injEq, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

private theorem factorNZ (f : ZMod N →+* ZMod p) (P : Triple N) (u s t : ZMod N)
    (h : f (slopeStep P u s t).z ≠ 0) : f P.z ≠ 0 ∧ f t ≠ 0 := by
  simp only [slopeStep, map_mul, mul_ne_zero_iff] at h
  exact ⟨h.1.1, h.1.2⟩

private theorem nz_coprime (d : ZMod p) (hd : d ≠ 0) : d.val.Coprime p := by
  apply (ZMod.isUnit_iff_coprime _ _).mp
  rw [ZMod.natCast_zmod_val]
  exact isUnit_iff_ne_zero.mpr hd

private theorem readTwice (f : ZMod N →+* ZMod p) (a : ZMod N) (P : Triple N)
    (h : f (twice a P).z ≠ 0) :
    f P.z ≠ 0 ∧ checkedAdd (f a) (readPoint f P) (readPoint f P) =
      some (readPoint f (twice a P)) := by
  obtain ⟨hz, ht⟩ := factorNZ f P P.x (3 * P.x * P.x + a * P.z * P.z) (2 * P.y * P.z) h
  refine ⟨hz, ?_⟩
  have hn := ht
  simp only [map_mul, map_ofNat, mul_ne_zero_iff] at hn
  have hd : 2 * (f P.y / f P.z) ≠ 0 := mul_ne_zero hn.1.1 (div_ne_zero hn.1.2 hz)
  have he : f P.y / f P.z ≠ -(f P.y / f P.z) := by
    intro he
    exact hd (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)
  have hs : (3 * (f P.x / f P.z)^2 + f a) * (2 * (f P.y / f P.z))⁻¹ =
      f (3 * P.x * P.x + a * P.z * P.z) / f (2 * P.y * P.z) := by
    simp only [map_add, map_mul, map_ofNat, ← div_eq_mul_inv]
    field_simp
  change checkedAdd (f a) (some _) (some _) = _
  rw [checkedAdd, if_pos rfl, if_neg he, if_pos rfl, checkedStep,
    if_pos (nz_coprime _ hd), hs, readSlope f P _ _ _ hz ht]
  rfl

private theorem readPlus (f : ZMod N →+* ZMod p) (a v : ZMod N) (P : Triple N)
    (h : f (plusBase v P).z ≠ 0) :
    f P.z ≠ 0 ∧ checkedAdd (f a) (readPoint f P) (some (f v, f v)) =
      some (readPoint f (plusBase v P)) := by
  obtain ⟨hz, ht⟩ := factorNZ f P (v * P.z) (P.y - v * P.z) (P.x - v * P.z) h
  refine ⟨hz, ?_⟩
  have hn := ht
  rw [map_sub, map_mul] at hn
  have he : f P.x / f P.z ≠ f v := fun e => hn (sub_eq_zero.mpr ((div_eq_iff hz).mp e))
  have hd := sub_ne_zero.mpr he
  have hs : (f P.y / f P.z - f v) * (f P.x / f P.z - f v)⁻¹ =
      f (P.y - v * P.z) / f (P.x - v * P.z) := by
    rw [← div_eq_mul_inv, div_eq_div_iff hd ht, map_sub, map_sub, map_mul]
    field_simp
  have hu : f (v * P.z) / f P.z = f v := by rw [map_mul, mul_div_cancel_right₀ _ hz]
  have hw := readSlope f P (v * P.z) (P.y - v * P.z) _ hz ht
  rw [hu] at hw
  change checkedAdd (f a) (some _) (some _) = _
  rw [checkedAdd, if_neg he, checkedStep, if_pos (nz_coprime _ hd), hs, hw]
  rfl

private theorem mulBit {r : ℕ} {a : ZMod r} {V Q T : RawPoint r} (n : ℕ) (b : Bool)
    (hq : checkedMul a V n = some Q) (ht : checkedAdd a Q Q = some T) :
    checkedMul a V (Nat.bit b n) = if b then checkedAdd a T V else some T := by
  rw [checkedMul, Nat.binaryRec_eq b n (Or.inl rfl)]
  change (do
    let P ← checkedMul a V n
    let S ← checkedAdd a P P
    if b then checkedAdd a S V else some S) = _
  rw [hq]
  simp [ht, Bind.bind, Option.bind]

private theorem readPartial (f : ZMod N →+* ZMod p) (a v : ZMod N) (t n : ℕ)
    (hn : 0 < n) (h : f (partialPoint a v t n).z ≠ 0) :
    checkedMul (f a) (some (f v, f v)) n = some (readPoint f (partialPoint a v t n)) := by
  induction t generalizing n with
  | zero => simp [partialPoint] at h
  | succ t ih =>
    rw [partialPoint] at h ⊢
    by_cases hn1 : n = 1
    · subst n
      have hh := mulBit (a := f a) (V := some (f v, f v)) (Q := none) (T := none)
        0 true (by simp [checkedMul]) (by rfl)
      simpa [Nat.bit_true, readPoint, checkedAdd] using hh
    rw [if_neg hn1] at h ⊢
    let P := partialPoint a v t (n / 2)
    have hpos : 0 < n / 2 := by omega
    by_cases hpar : n % 2 = 0
    · change f (if n % 2 = 0 then twice a P else plusBase v (twice a P)).z ≠ 0 at h
      rw [if_pos hpar] at h
      obtain ⟨hz, ht⟩ := readTwice f a P h
      have hm := mulBit (n / 2) false (ih (n / 2) hpos hz) ht
      rw [show Nat.bit false (n / 2) = n by change 2 * (n / 2) = n; omega] at hm
      simpa only [hpar, if_true, Bool.false_eq_true, if_false] using hm
    · change f (if n % 2 = 0 then twice a P else plusBase v (twice a P)).z ≠ 0 at h
      rw [if_neg hpar] at h
      obtain ⟨hu, ha⟩ := readPlus f a v (twice a P) h
      obtain ⟨hz, ht⟩ := readTwice f a P hu
      have hm := mulBit (n / 2) true (ih (n / 2) hpos hz) ht
      rw [show Nat.bit true (n / 2) = n by change 2 * (n / 2) + 1 = n; omega] at hm
      simpa only [hpar, if_false] using hm.trans ha

private theorem verifyTest [NeZero N] (f : ZMod N →+* ZMod p) (q A V : ℕ)
    (ho : q % 2 = 1) (hq : 2 ≤ q) (h : lastTest N q A V = true) :
    checkedMul (f A) (some (f V, f V)) q = some none := by
  let a : ZMod N := A
  let v : ZMod N := V
  let P := partialPoint a v (q.log2 + 1) (q / 2)
  let U := twice a P
  simp only [lastTest, Bool.and_eq_true, beq_iff_eq] at h
  have hz : f U.z ≠ 0 := (inverse_reduces f (z := U.z) h.1.1).1
  have hx : U.x = v * U.z := h.1.2
  have hy : U.y = -(v * U.z) := h.2
  have hu : readPoint f U = some (f v, -f v) := by
    simp [readPoint, hx, hy, mul_div_cancel_right₀ _ hz, neg_div]
  obtain ⟨hP, hd⟩ := readTwice f a P hz
  have hp := readPartial f a v (q.log2 + 1) (q / 2) (by omega) hP
  have hm := mulBit (q / 2) true hp hd
  rw [show Nat.bit true (q / 2) = q by change 2 * (q / 2) + 1 = q; omega] at hm
  change checkedMul (f a) (some (f v, f v)) q =
    if true then checkedAdd (f a) (readPoint f U) (some (f v, f v)) else some (readPoint f U) at hm
  rw [hu] at hm
  simpa [checkedAdd, a, v] using hm

set_option maxRecDepth 22000 in
set_option maxHeartbeats 0 in
/-- A prime-order point modulo every prime divisor gives a certificate for N
when the order exceeds the elementary point-count bound at sqrt N. -/
theorem prime_of_public_certificate {N q : ℕ}
    (hN : 1 < N) (hq : q.Prime) (hsize : N < (q / 2) ^ 2)
    (A V : ℕ) (ho : q % 2 = 1)
    (hy : (2 * (V : ZMod N)).val.Coprime N) (h : lastTest N q A V = true) :
    N.Prime := by
  let a : ZMod N := A
  let x : ZMod N := V
  let y := x
  let b := y ^ 2 - x ^ 3 - a * x
  have heq : y ^ 2 = x ^ 3 + a * x + b := by unfold b; ring
  by_contra hnot
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero N := ⟨by omega⟩
  let f := ZMod.castHom (Nat.minFac_dvd N) (ZMod p)
  have on : (shortCurve (f a) (f b)).Nonsingular (f x) (f y) := by
    rw [Affine.nonsingular_iff', Affine.equation_iff]
    constructor
    · simpa [shortCurve] using congrArg f heq
    · apply Or.inr
      simpa [shortCurve, y, x, map_ofNat] using (inverse_reduces f (z := 2 * y) hy).1
  let P := Affine.Point.some _ _ on
  have hzero : q • P = 0 := by
    have hcheck := verifyTest f q A V ho hq.two_le h
    have hcoords := checkedMul_correct (RingHom.id (ZMod p)) (a := f a) (b := f b)
      P (P := some (f x, f y)) rfl q hcheck
    generalize HE : q • P = Q at hcoords ⊢
    cases Q <;> simp_all [coordinates, reducePoint, Affine.Point.zero_def]
  have horder : addOrderOf P = q := by
    rcases (Nat.dvd_prime hq).mp (addOrderOf_dvd_of_nsmul_eq_zero hzero) with he | he
    · exact (Affine.Point.some_ne_zero on (AddMonoid.addOrderOf_eq_one_iff.mp he)).elim
    · exact he
  let : Fintype (shortCurve (f a) (f b)).Point :=
    Fintype.ofInjective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hcard : Fintype.card (shortCurve (f a) (f b)).Point ≤ 2 * p + 1 := by
    simpa [Fintype.card_option, Fintype.card_prod, ZMod.card, mul_comm, add_comm] using
      Fintype.card_le_of_injective (pointTag (f a) (f b)) (pointTag_injective _ _)
  have hdvd : q ∣ Fintype.card (shortCurve (f a) (f b)).Point := by
    rw [← horder]
    exact addOrderOf_dvd_card
  have hc : q ≤ 2 * p + 1 := (Nat.le_of_dvd Fintype.card_pos hdvd).trans hcard
  have hpbound : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnot
  have hhalf : q / 2 ≤ p := by omega
  exact (not_le_of_gt hsize) ((Nat.pow_le_pow_left hhalf 2).trans hpbound)

end DecInterval.MO239499

namespace DecInterval.MO239499

variable {N : ℕ}

/- Check the homogeneous recurrence in natural numbers, reducing only
at the boundaries of arithmetic expressions. The map back into ZMod
below identifies the computations at every prefix of the multiplier. -/
private structure Coords where
  x : ℕ
  y : ℕ
  z : ℕ

private def Coords.read (N : ℕ) (P : Coords) : Triple N := ⟨P.x, P.y, P.z⟩

private def minus (N x y : ℕ) := x + (N - y % N)

private theorem minus_eq (N x y : ℕ) [NeZero N] :
    (minus N x y : ZMod N) = (x : ZMod N) - y := by
  unfold minus
  rw [Nat.cast_add, Nat.cast_sub (Nat.mod_lt y (NeZero.pos N)).le,
    ZMod.natCast_mod, ZMod.natCast_self, zero_sub, sub_eq_add_neg]

private def step (N : ℕ) (P : Coords) (u s t : ℕ) : Coords :=
  let t₂ := t * t % N
  let w := minus N (s * s * P.z % N) ((P.x + u) * t₂)
  ⟨t * w % N, minus N (s * minus N (P.x * t₂ % N) w % N) (P.y * t * t₂),
   P.z * t * t₂ % N⟩

private def dbl (N A : ℕ) (P : Coords) : Coords :=
  step N P P.x ((3 * P.x * P.x + A * P.z * P.z) % N) (2 * P.y * P.z % N)

private def inc (N V : ℕ) (P : Coords) : Coords :=
  let d := V * P.z
  step N P d (minus N P.y d) (minus N P.x d)

private def run (N A V : ℕ) : ℕ → ℕ → Coords
  | 0, _ => ⟨0,0,0⟩
  | t+1, n =>
    if n = 1 then ⟨V,V,1⟩ else
      let U := dbl N A (run N A V t (n / 2))
      if n % 2 = 0 then U else inc N V U

private theorem read_step [NeZero N] (P : Coords) (u s t : ℕ) :
    (step N P u s t).read N = slopeStep (P.read N) u s t := by
  simp only [step, Coords.read, slopeStep, ZMod.natCast_mod, Nat.cast_mul,
    minus_eq, Nat.cast_add]

private theorem read_dbl [NeZero N] (A : ℕ) (P : Coords) :
    (dbl N A P).read N = twice A (P.read N) := by
  rw [dbl, read_step]
  simp only [twice, Coords.read, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat]

private theorem read_inc [NeZero N] (V : ℕ) (P : Coords) :
    (inc N V P).read N = plusBase V (P.read N) := by
  simp only [inc, read_step]
  simp only [Coords.read, plusBase, minus_eq, Nat.cast_mul]

private theorem read_run [NeZero N] (A V t n : ℕ) :
    (run N A V t n).read N = partialPoint A V t n := by
  induction t generalizing n with
  | zero => simp [run, Coords.read, partialPoint]
  | succ t ih =>
    rw [run, partialPoint]
    by_cases h : n = 1
    · simp [h, Coords.read]
    simp only [if_neg h]
    by_cases hp : n % 2 = 0 <;> simp only [hp, if_true, if_false,
      read_inc, read_dbl, ih]

private def fast (N q A V : ℕ) : Bool :=
  let P := dbl N A (run N A V (q.log2 + 1) (q / 2))
  (P.z.gcd N == 1) && (P.x % N == V * P.z % N) && ((P.y + V * P.z) % N == 0)

private theorem fast_sound [NeZero N] (q A V : ℕ) (h : fast N q A V = true) :
    lastTest N q A V = true := by
  let P := dbl N A (run N A V (q.log2 + 1) (q / 2))
  have er : P.read N = twice (N := N) A (partialPoint A V (q.log2 + 1) (q / 2)) := by
    unfold P
    rw [read_dbl, read_run]
  simp only [fast, Bool.and_eq_true, beq_iff_eq] at h
  change (P.z.gcd N = 1 ∧ P.x % N = V * P.z % N) ∧ (P.y + V * P.z) % N = 0 at h
  simp only [lastTest, Bool.and_eq_true, beq_iff_eq, ← er, Coords.read]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [ZMod.val_natCast, ← Nat.gcd_rec N P.z, Nat.gcd_comm]
    exact h.1.1
  · simpa only [ZMod.natCast_mod, Nat.cast_mul] using
      congrArg (fun x : ℕ => (x : ZMod N)) h.1.2
  · apply eq_neg_of_add_eq_zero_left
    simpa only [ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Nat.cast_zero] using
      congrArg (fun x : ℕ => (x : ZMod N)) h.2

def linkOK (N q A V : ℕ) : Bool :=
  Nat.blt 1 N && Nat.blt N ((q / 2) ^ 2) && (q % 2 == 1) &&
    ((2 * (V : ZMod N)).val.gcd N == 1) && fast N q A V

theorem link {N q : ℕ} (hq : q.Prime) (A V : ℕ) (h : linkOK N q A V = true) :
    N.Prime := by
  simp only [linkOK, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hN, hs⟩, ho⟩, hy⟩, hc⟩ := h
  let : NeZero N := ⟨by omega⟩
  exact prime_of_public_certificate hN hq hs A V ho hy (fast_sound q A V hc)

/- Each group begins with a prime already checked. Every link supplies
a new candidate and two point parameters, using the previous prime
as its order. The proof checks every link before advancing. -/
def ladder (target : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → Bool
  | q, [] => q == target
  | q, (n,A,V) :: ls => linkOK n q A V && ladder target n ls

theorem ladder_sound {q : ℕ} (hq : q.Prime) (n : ℕ) (ls : List (ℕ × ℕ × ℕ))
    (h : ladder n q ls = true) : n.Prime := by
  induction ls generalizing q with
  | nil =>
    have hn : q = n := eq_of_beq h
    exact hn ▸ hq
  | cons l ls ih =>
    rcases l with ⟨m,A,V⟩
    rw [ladder, Bool.and_eq_true] at h
    exact ih (link hq A V h.1) h.2

end DecInterval.MO239499

namespace DecInterval.TwoPositions

open DecInterval.SemiprimeCert

/-- Composite check: `w > 0` is a proper factor, `w = 0` means base-2 Fermat failure. -/
def compOK (N w : ℕ) : Bool :=
  match w == 0 with
  | true => Nat.blt 2 N && (N % 2 == 1) && Nat.blt N (2 ^ 2048) && (powMod N 2048 2 (N - 1) 1 != 1)
  | false => Nat.blt 1 w && Nat.blt w N && (N % w == 0)

theorem comp_sound (N w : ℕ) (h : compOK N w = true) : ¬ N.Prime := by
  intro hp
  by_cases hw : w = 0
  · subst hw
    simp only [compOK, beq_self_eq_true, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨h2, hodd⟩, hbig⟩, hf⟩ := h
    apply hf
    rw [powMod_eq _ _ _ _ _ (by omega), one_mul]
    have hcop : Nat.Coprime 2 N := by
      rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
      intro hd; rcases (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd with rfl
      omega
    have := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
    unfold Nat.ModEq at this
    rw [this, Nat.one_mod_eq_one.2 (by omega)]
  · have hwf : (w == 0) = false := beq_false_of_ne hw
    simp only [compOK, hwf, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases hp.eq_one_or_self_of_dvd w (Nat.dvd_of_mod_eq_zero h3) with h | h <;> omega

-- Table entry for k = 301 + i, with one column per leading digit.
-- A sentinel of 1 marks an exceptional row treated with two positions.
def factors : List (ℕ × ℕ) :=
  [(0, 19), (0, 13), (0, 0), (7, 47), (379, 7), (8287, 71),
   (19, 223), (0, 13), (31, 17), (7, 23), (251, 7), (0, 31981),
   (61, 63487), (0, 13), (0, 0), (7, 59), (255419, 7), (0, 61),
   (0, 19), (0, 13), (71, 103), (7, 0), (59, 7), (31, 1321),
   (19, 17), (17, 13), (149, 0), (7, 0), (191, 7), (127, 0),
   (0, 0), (129793, 13), (2441, 65033), (7, 0), (5021, 7), (1433, 1117),
   (0, 19), (47, 13), (31, 1709), (7, 277), (6199, 7), (17, 4957),
   (19, 83), (23, 13), (2411, 757), (7, 0), (0, 7), (1753, 577),
   (761, 776267), (313, 13), (401, 6211), (7, 683), (29, 7), (31, 23),
   (0, 19), (71, 13), (13229, 17), (7, 337), (2969, 7), (89, 7547),
   (19, 409), (0, 13), (569, 0), (7, 0), (119929, 7), (23, 0),
   (0, 2963), (263, 13), (31, 113), (7, 359), (0, 7), (127, 757),
   (61, 17), (17, 13), (210491, 0), (7, 23), (8311, 7), (0, 61),
   (19, 1321), (156089, 13), (29, 127051), (7, 97), (0, 7), (31, 83),
   (4211, 107), (1, 13), (1319, 0), (7, 2557), (3061, 7), (17, 8831),
   (71, 19), (0, 13), (4759, 29), (7, 131), (0, 7), (113, 47),
   (19, 29753), (199, 13), (31, 757), (7, 159503), (1, 7), (0, 174469),
   (0, 2027), (89, 13), (1181, 17), (7, 1777), (181, 7), (2879, 92269),
   (29, 19), (23, 13), (251, 71), (7, 0), (631, 7), (31, 263),
   (19, 37061), (0, 13), (0, 0), (7, 0), (9239, 7), (0, 23),
   (33749, 17), (17, 13), (0, 103), (7, 0), (17291, 7), (71, 757),
   (269, 19), (0, 13), (31, 0), (7, 0), (151121, 7), (23, 59),
   (19, 0), (953, 13), (0, 0), (7, 288061), (29, 7), (17, 61),
   (59, 260809), (34217, 13), (509, 0), (7, 23), (0, 7), (31, 0),
   (3121, 19), (11497, 13), (109, 269), (7, 0), (2741, 7), (0, 347),
   (19, 0), (476401, 13), (0, 17), (7, 0), (3881, 7), (127, 146917),
   (378229, 103), (921887, 13), (31, 5623), (7, 229), (71, 7), (2143, 0),
   (122299, 19), (0, 13), (29, 0), (7, 83), (0, 7), (84793, 0),
   (19, 17), (17, 13), (6029, 0), (7, 181), (4079, 7), (31, 0),
   (149, 234361), (23, 13), (491, 29), (7, 97), (44449, 7), (4513, 431),
   (2459, 19), (983, 13), (811, 12479), (7, 0), (0, 7), (17, 23),
   (19, 311), (0, 13), (31, 701), (7, 59), (23399, 7), (89, 0),
   (29, 1151), (0, 13), (499, 997), (7, 191), (59, 7), (23, 61),
   (0, 19), (431, 13), (47251, 17), (7, 0), (0, 7), (31, 0),
   (19, 29), (5953, 13), (439, 83), (7, 23), (659, 7), (16879, 661),
   (251, 331249), (157127, 13), (3359, 0), (7, 251353), (409, 7), (0, 71),
   (16421, 17), (17, 13), (31, 42227), (7, 167), (29, 7), (47, 0),
   (19, 1913), (0, 13), (5821, 103), (7, 0), (0, 7), (2657, 0),
   (0, 223), (487, 13), (71, 2549), (7, 9059), (0, 7), (17, 47),
   (24469, 19), (89, 13), (200789, 619), (7, 0), (31489, 7), (127, 0),
   (19, 686141), (23, 13), (1699, 499), (7, 107), (0, 7), (1, 0),
   (12589, 277), (723479, 13), (29, 17), (7, 0), (401, 7), (0, 23),
   (61, 19), (0, 13), (59, 529183), (7, 0), (1361, 7), (1657, 61),
   (19, 103), (0, 13), (251, 29), (7, 0), (0, 7), (23, 6047),
   (151, 17), (17, 13), (131, 0), (7, 313), (55411, 7), (0, 404977),
   (0, 19), (0, 13), (0, 0), (7, 23), (20411, 7), (89087, 1621),
   (19, 4457), (167, 13), (31, 0), (7, 47), (1109, 7), (17, 7331),
   (0, 379), (0, 13), (0, 21997), (7, 71), (181, 7), (0, 757),
   (0, 19), (689233, 13), (0, 191), (7, 0), (1549, 7), (31, 0),
   (19, 0), (199, 13), (0, 17), (7, 78623), (0, 7), (0, 3889)]

def exceptional (k c : ℕ) : Bool :=
  ((k == 386) && (c == 5)) || ((k == 401) && (c == 5)) || ((k == 546) && (c == 5))

def row (k : ℕ) : Bool :=
  let w := factors.getD (k - 301) (0, 0)
  [5, 8].all fun c =>
    exceptional k c || compOK (((c+1) * 10^k - 3) / 3) (if c == 5 then w.1 else w.2)

theorem row_mem {l k : ℕ} (h : (List.range' l 12).all row = true)
    (lo : l ≤ k) (hi : k < l + 12) : row k = true := by
  apply List.all_eq_true.mp h
  exact List.mem_range'.mpr ⟨k - l, by omega, by omega⟩

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_301 : (List.range' 301 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_313 : (List.range' 313 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_325 : (List.range' 325 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_337 : (List.range' 337 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_349 : (List.range' 349 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_361 : (List.range' 361 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_373 : (List.range' 373 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_385 : (List.range' 385 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_397 : (List.range' 397 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_409 : (List.range' 409 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_421 : (List.range' 421 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_433 : (List.range' 433 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_445 : (List.range' 445 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_457 : (List.range' 457 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_469 : (List.range' 469 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_481 : (List.range' 481 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_493 : (List.range' 493 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_505 : (List.range' 505 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_517 : (List.range' 517 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_529 : (List.range' 529 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_541 : (List.range' 541 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_553 : (List.range' 553 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_565 : (List.range' 565 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_577 : (List.range' 577 12).all row = true := by decide +kernel

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem row_589 : (List.range' 589 12).all row = true := by decide +kernel

theorem table (k : ℕ) (lo : 300 < k) (hi : k ≤ 600) : row k = true := by
  by_cases h301 : k < 313
  · exact row_mem row_301 (by omega) h301
  by_cases h313 : k < 325
  · exact row_mem row_313 (by omega) h313
  by_cases h325 : k < 337
  · exact row_mem row_325 (by omega) h325
  by_cases h337 : k < 349
  · exact row_mem row_337 (by omega) h337
  by_cases h349 : k < 361
  · exact row_mem row_349 (by omega) h349
  by_cases h361 : k < 373
  · exact row_mem row_361 (by omega) h361
  by_cases h373 : k < 385
  · exact row_mem row_373 (by omega) h373
  by_cases h385 : k < 397
  · exact row_mem row_385 (by omega) h385
  by_cases h397 : k < 409
  · exact row_mem row_397 (by omega) h397
  by_cases h409 : k < 421
  · exact row_mem row_409 (by omega) h409
  by_cases h421 : k < 433
  · exact row_mem row_421 (by omega) h421
  by_cases h433 : k < 445
  · exact row_mem row_433 (by omega) h433
  by_cases h445 : k < 457
  · exact row_mem row_445 (by omega) h445
  by_cases h457 : k < 469
  · exact row_mem row_457 (by omega) h457
  by_cases h469 : k < 481
  · exact row_mem row_469 (by omega) h469
  by_cases h481 : k < 493
  · exact row_mem row_481 (by omega) h481
  by_cases h493 : k < 505
  · exact row_mem row_493 (by omega) h493
  by_cases h505 : k < 517
  · exact row_mem row_505 (by omega) h505
  by_cases h517 : k < 529
  · exact row_mem row_517 (by omega) h517
  by_cases h529 : k < 541
  · exact row_mem row_529 (by omega) h529
  by_cases h541 : k < 553
  · exact row_mem row_541 (by omega) h541
  by_cases h553 : k < 565
  · exact row_mem row_553 (by omega) h553
  by_cases h565 : k < 577
  · exact row_mem row_565 (by omega) h565
  by_cases h577 : k < 589
  · exact row_mem row_577 (by omega) h577
  exact row_mem row_589 (by omega) (by omega)

theorem classify (k c : ℕ) (lo : 300 < k) (hi : k ≤ 600)
    (hc : c = 5 ∨ c = 8) (hp : (((c+1) * 10^k - 3) / 3).Prime) :
    (k = 386 ∧ c = 5) ∨ (k = 401 ∧ c = 5) ∨ (k = 546 ∧ c = 5) := by
  have hr := table k lo hi
  simp only [row, List.all_eq_true, Bool.or_eq_true] at hr
  have hcm : c ∈ [5, 8] := by
    rcases hc with rfl | rfl <;> simp
  rcases hr c hcm with he | h
  · simpa only [exceptional, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] using he
  · exact absurd hp (comp_sound _ _ h)

open ArithmeticFunction in
theorem twoFactors {s p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hs : s = p * q) : cardFactors s = 2 := by
  rw [hs, cardFactors_mul hp.ne_zero hq.ne_zero,
    cardFactors_apply_prime hp, cardFactors_apply_prime hq]

end DecInterval.TwoPositions

namespace DecInterval.DigitCertificates

open DecInterval.SemiprimeCert

theorem terminalPrime (p : ℕ) (rows : List (ℕ × ℕ × List (ℕ × ℕ)))
    (h : seqOK rows [] = true) (hp : (rows.map Prod.fst).contains p = true) : p.Prime := by
  obtain ⟨entry, he, rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp hp)
  exact seq_sound rows [] h (by simp) entry he

-- k = 386, decimal positions 1 and 244.
set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_0 : Nat.Prime 25309600244287 :=
  terminalPrime _ [(659413273, 11, [(2, 3), (3, 1), (7, 1), (17, 1), (373, 1), (619, 1)]), (25309600244287, 6, [(2, 1), (3, 1), (6397, 1), (659413273, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_5 : Nat.Prime 699823503402489627603824001446751000609738005169637453 :=
  DecInterval.MO239499.ladder_sound p386_0 _
    [(31566032181439699249, 0, 1623048262804768657),
     (7455798490604562316974412975277101, 0, 2186398753451241507998633205953446),
     (269682419874485989094363617251206900208109471, 0, 37379138185520610896987553190833929531159051),
     (17990783912246834818474099630791174368152090197361, 0, 2797788249323029435190603390669181181695793249529),
     (699823503402489627603824001446751000609738005169637453, 0, 214024743752549281004074094471111818351490037186155298)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_10 : Nat.Prime 85964915708695425143765107263440390269531987510144419902295168519959249945469519709364532787 :=
  DecInterval.MO239499.ladder_sound p386_5 _
    [(16838730445474650315668140413120053588152025817550576666089697, 0, 12981859416933852228617882820594760139612629974903307480208144),
     (2512439413004845022610032882776284198324361586229454957795489191640089358123, 0, 1761673198619591652007626528707022479298295175101244400880226882346340239418),
     (94867199795649943208732231620749715044540718319525005323015683549684315227736947, 0, 14425002939488961920326066325589855179363295387372995119471880425161932792485979),
     (1115674034531166292163280735911337671566370600369497648458287835728002379589184236117307, 419348975099005526470158610222588910490816892878175820950499088620830147732543542723852, 165187165190463613067435625102768068051969612598852065663451201224031036217346345540573),
     (85964915708695425143765107263440390269531987510144419902295168519959249945469519709364532787, 0, 29002082448128950174359574796658566279889811507177681526669347161904942911665355467869712571)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_15 : Nat.Prime 704611337455192100354300773493139333043118232319137536074707122902726083949779116283826220263761562482590061401520211533074612737 :=
  DecInterval.MO239499.ladder_sound p386_10 _
    [(14638707601286617861456328820569473737827793557147609723454450363012420718544194566619925985778771, 0, 9125928097108341566991726601771661102050480588387713917679884912258177858290880791941741107730951),
     (251408736189151089087409186508692360925046556532080962038214553548794212837101793857998876115061715967161, 238850947770892501770638795778333405578713329684299543795930147454583394149486470681913223412305017097978, 157041793922635630978596412189509118889950413971330850256460620226585304029010833325926816273836927044046),
     (6895750693083640243724103064648410443552788598279573402902157956989404877082115235025168985679915533775106433573, 1667779301831226070060570565937443391827999921189537321869389618477516334155961948494009255580356874008947754472, 2099705365593922573215929845199664939900179797699818583647318706426309947918712706219191438225054674695304979997),
     (239297471454502149454713795302331741551481612594827874077547882053513391501482233437895257225188929933810741659061242937, 55074857305803837971636645534874560051740590512254287221968675183659370578556166518087309685713566117596695513282980986, 17472616377435420110723767144730022881879004078541867059966702304351919913295466068876272417700905741835008105982033782),
     (704611337455192100354300773493139333043118232319137536074707122902726083949779116283826220263761562482590061401520211533074612737, 0, 524690553648263276372014093574561897102636858541617781256636912304800258733239674511025697540038522384778905653218152844018638987)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_20 : Nat.Prime 16429406413078873823968128818610563088162777030868026241307896095661571770336757239728753470949730971030207203518453972875980469517668537372572123003377 :=
  DecInterval.MO239499.ladder_sound p386_15 _
    [(13043765078970516161758815918904995333294204716691874067814978259182297578621249172277485640303317158172600975742507854239915857166249, 1767043436273356108732136802162920138861513288974404313560846750000314360645223169515412497745170604152510052472613835166561251786325, 12775771265134687769072285435618389327731431628730376676006840467637132644066502730531808493567805167660435170271665859442079071902227),
     (174121220039177420243318433701462782704144338763119826931262144781825062107046378900922438519505711178896237404576116704445820315818972267, 132972429034846688759790991973485133543311129084813725028417645420555788810272738042841312539485601926936784625952028095482286203312903398, 115763297970683467782431829880169147551062213632187775281058146936290235105497967266934046627123461247444348272479666523342774509411395815),
     (36242287223834544959125272064357269443171419247510813256780627863468195892929691073601208767262987334776510298338758532467094810388549548562421, 24819558419730558039159869037393090026884641896030867016301673133286040527553088231258404225204480984405187565632123237744806566685969215886298, 29658916648750773785952683100281154064674030115229348689297828177869622112378568842068100230857243217759356906561631175266182012160225988123356),
     (187300140372776928348759406028598368482309894671135882911042284798403636357174702737521172095747190511689504734721377376584822736292563170540338029, 130168760436149960472376736991624324826965074761131382818171968658393278863983846032417317174372267039207332588153788815642307587296489404750287985, 51811463026999897761784988349262738376488059037491023886688800689427714428764725093774011293817614433753627765344455535613623826500692023936812986),
     (16429406413078873823968128818610563088162777030868026241307896095661571770336757239728753470949730971030207203518453972875980469517668537372572123003377, 0, 14755113333605015333207672679414840344373858518131836050742542511240251660498366569676668406710873644819100102029190930418076491224148331018601144814114)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_25 : Nat.Prime 21431703779394303761617546105700277131788751609569463510754359138504677787833582784764909908877552484630141321218084256858987187931293834589874032048118682382065045946222296134836631 :=
  DecInterval.MO239499.ladder_sound p386_20 _
    [(26323025074972660405206396162725859746632069755742252468432176000823341149781447469087420220711413720195247074186971521875346735271616274042969390680904830646057, 5103838908783225806270092932696397479041887541685224278315748198046901726290374065141402023868236688969651628289715707003802480241962787057169332386617283123671, 22635579508509015206852820299310103957032618943892851805076696227706477821496242330012636056395233592853626140597637518278491021225655944905215301845525103625162),
     (4164099405753146237110644489977647093731668929044049521801418883795878215348430976396548328476627691224137464984832315270759789655039179704315354226056572186371213397289, 790954522077812648258920748595102099927137585034554065240653469035995421242783586922873945218637391655815266527945164504624823931631383613413789445723353044582419615596, 145194888380117397931632371796770458602520138718305637170077638367143453754024421000171534539443161042968881235974189671806798113782284473509795971207250590175114629034),
     (33312795246025169896885155919821176749853351432352396174411351070367025722787447811167837774638994139913255225525040422093842691799926675530473433653576591463026993263381, 33263903349880989617777516255313154141034853077306615219372960927556248244286008346624962007416656604768248948281352820283665308896698649461016678705071188757365529047688, 10954269328324468374638745418916669444077548838645894842647402839310781539605031883403562048676435732037100583422986451181467110657434699679594023023921850040004620073193),
     (3586055782644117489059893264456910034768213574989870743383033120022869585006623181976592918500323767211178639211645198700414878418753115792246672126187491965131796740258064589, 1823135043201668355833456412561513477198227022277738914960719591630885001299603385352607149710974637922099239666916329634353344415049930556477126509007765862766820906688002597, 1769434027634813411721337990420180252467961601369745471169412685178242363594263358162052795442695552626100107807757075088633518695095485965543089737917961245990291349663265788),
     (21431703779394303761617546105700277131788751609569463510754359138504677787833582784764909908877552484630141321218084256858987187931293834589874032048118682382065045946222296134836631, 19039044854731944127432269357408405890473849947258222783089417830714445607903331547445028973457633721003991508199878807008911307762616105084974238468091900704602011082027398072569712, 8853342849257563636059602250813620038139535513645375195150978046912573167253149315318613232249074922320942755842032809840384439175839546353594001936684401013497866747525623438420112)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_30 : Nat.Prime 84446207914660647509349145073288450336357680002675029975033038857086932389733857375936637375783766442849727826954066967778825343371723952742790096694940001355625897508888448857754923505860573858918571603 :=
  DecInterval.MO239499.ladder_sound p386_25 _
    [(150021926455760126331322822739901939922521261266986244575280513969532744514835079493354369365507894669454752710430669333778266802937274791055691509757841192426396706068290790758697153, 137150138550896761021856190829838324071987279240945764989906347963736164883977045517284618836681968206972584691135246098649641652941295694202165537113320610745037964064634910611218484, 58630985118731102420176379992302352076427317755065910319164304183591873365504168962900663369540554051747949663640225864242818641180125089961688915515732946625156921836762375880786048),
     (1222546981363016872209362103891835176465296305658545479365799092560426618046221872671042945192523495463822391043613571546874532035178223891792652713026206889039320403792228431891999380672443, 248061042817584176301303999179810925338697070353469550094508096914548990220531374188533816638628145435111708633684949220529560107590579691860444205843988493762123212065255271776529870630039, 1063433849313748057631449756867437449463175056633755496743757351671452901136740953631062389958887830376773450565307994405047864622428666308907412246366987968245836449834559542406211651709928),
     (8923370416968660150256133996306504953020197735001723453890967576598553885119373448625942456960231477296668183465111790881339603785606785924513112962378633380848543352933624789761385105095663183, 0, 6130161179821581491746714877798380881967501098317897186054040214274437404152430711450054534994711424657234097725599959005937157218530207763942431268792302754160228098820427741217537590341750659),
     (53656226317232553483490133719791014282510448980565363128246388038087104511222792546587791993701871757587810332675573516126202337032221947708326181047046640253788084646893979495506553472244529651661, 9173957745538919571819604596080980140511724152268580543913692128784585107068229608995277253571709009941437110504088850024141130845892114742724642698713949958351468234378730811320944540235809945538, 19249948733527692211576666717617696915003089367569849117796735238274483658467489605310106846414128591964849398841814103141191886074665633106462948034808980978916334179179616107076533887582981019410),
     (84446207914660647509349145073288450336357680002675029975033038857086932389733857375936637375783766442849727826954066967778825343371723952742790096694940001355625897508888448857754923505860573858918571603, 2364088138194258654344069622088708570468644514961923222222688085159121705414537191306975616234476412894985202704491923360356131971285458208176042647586551964841438052959146709991439635660487178587900401, 26010385061454941759975883583829868846005662096995097565795316389886803553429121902643140420148068695869904864470693542769740866938526207849242622467733103968017593213174619857240562911475838012804420176)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_35 : Nat.Prime 27087516634635491041069889304290393195043098375263725217973826098288961736038612303777291226857990471872679601172062381402140439929476378194750757391266323122529273213774586739504261677285770179369768121112213535740058626025374139461512084786148152315502941 :=
  DecInterval.MO239499.ladder_sound p386_30 _
    [(11723135583642626686266832847922448590004114899433566460166260540285996384714197630961047819720740599192805902470651198997719795002691179462120658504305379179149386356937248962161208814987271956710799671306118303287211, 5802159816026166706828266959430713026191027013411202538606239891135571290832330873917887894848819929801952138503312958329315982110307823469549350396214770857838093973156300072703894357506203587661426634873816839887505, 5731259339509111396422048255830136928170633146838466678438174034021640570346304440542244397464733355271800682793484263307845211900588753909870327536682773754456751844038689665896373389494609308832650305282733843847407),
     (36986492766392487195171857635195325301462982507712902181824552004602318593773293525682105871218936590453302622224646379426234789221774380111606880602693863418112308943438988845473603242726690046703649427651244595652658951, 6802519049609694147392343564260966129307924911956546964214074992994472980922213249206787890580526760578085693166680585229874240813383504219814440138862703918155016742792820609644140851178819982686741840183454276656641490, 8055461670195695552928207967174796994000829208315939717291975626586343952038524170851617005130797084501984480309953339138315653594710119561258608948197783455221268307432720925190954976830059141614612925900673781732414287),
     (11955292002852109206044180230854725778493085687898072223839877242655625848339716759480329809177581749878582819791974244014322123509405496461988486328346313780349523596222478324575582749247439222816110634679909701779857448318111, 24760621670175952582745100477021059968974499956872230568972492243681480093542220273892405969781942090521660492422901189661133091925896026064164887336704560615167733166878897209973823126838863942631286612680890607606174581207, 10816400860337234570388943421965984881628069502395257163236680228377921612096104828136039718476115474258360698427913985808996402360223444086643011158002146609644559614803561424832905436721675901797703735329982437299113879877804),
     (154939872096531681390222407297751632457272685232592988117515929356450425300261562667559694767332418105638520828175331435671008898335445407490425428805954302186060855471781165634680436729821260223166123398878857971365267990275422457521269, 0, 99642358163529884225641659674364977355144882231746439338199973494205892335155087606270569424762630025145466980834255961039397403758636787545088274999865487794664624916941299366641181068470790803358198686674084155416000896102176772685326),
     (27087516634635491041069889304290393195043098375263725217973826098288961736038612303777291226857990471872679601172062381402140439929476378194750757391266323122529273213774586739504261677285770179369768121112213535740058626025374139461512084786148152315502941, 0, 22408465980307782847718586469583453780593434916689886974504267957323797434281897792404905581958677227790857485621431832727780352580917987955338880213717609574398213714646128164617259764060255316740582459505297927652484744417758950789646017311389248801621263)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_40 : Nat.Prime 46893915046110123322600416155548014818994510566718949039593148350196500278054042759908663330582864231552634424997625459763371575383113826434094179268198155131620981570650463867225291912040374060462528371664775087297206715067861964454000552352015509542142747406198805943802280698318684967268685739563273 :=
  DecInterval.MO239499.ladder_sound p386_35 _
    [(23532521751162997059780534758654651967081777888034065386071156185364984442300153375405496054325205249430380451565630850983676377085741061968929283041498182200633816881240386462445362291101910245871985356936234660872540957719721107293694966378973564882530349770271981, 22756481368100005478582248531994639128106466754255544865307326551631073840922965437259483828500789545424367184024020482891120068955770086489839146942763809696481507136074428113563152478681109792472477547811484199739222954851737775871901731904181631224094794683982929, 3472603838817030304493999563259759827679592937170879470254990265171960685864881020377652508325723388584335625101790657262506624469359177962900999502047073311544550272481230086193942509818555925672960580375722642780882327470485992845299020757973234266055708754211991),
     (1163777330682014856594386565954507158380062243674836669602762957991039940609511785027303401870598700405330034851726708104546731552398236389898336798054119488179480620939975805611251153391797793783628598202472846662685069070046935708015988577902246011628109100086967156809, 469563221005650473890950157915615276965373358879608187594093398011348682128708579762255104662989621254060307977737721503943628408160968177676491358285565126448970352101255545980284376534913189990803249657335494323464123847514306002161409856903319098262703574323333001765, 777971675972614243213287240781492118422561368298777393817730749727572952169589414098910677585900349820506058523145397610017787854648519732942436510228094956550451295461146466125478881328628271243142783956083681939899300457416072432204401564418736041875516688979748557331),
     (197424109780895482266877531842486070485841644437443535438635573168505585773029082753094947985523003792317284253198253890018007648314610495233951653274371894312483463735919044590084097511892043356636570276028017870794567557612970326036834131800436356601834442709792045206592480661448032384020857, 990208652071985345459716869369804469496151960353201567517935148836619376645767133900450231116388371698939633974106327692473159178020132084300682303562586019850620868341358246768928194714199901177433867245808626472807815196882970473566447517402954239941863637643685079598700219383085441275747, 115245804366775433437702507655772490736857658060295582127159955190466912763267070610379364651843468661155794826608164957022130008791433978618048473062199189900443535544146534453091089145696651918912460512741009168919350648419223548696864297518601142075117507156252527602998665138980791545448689),
     (1381968768466268375868142722897402493400891511062104748070449012179539100411203579271664635898661026546220989772387777230126053538202273466637661574826747494405077519225099289124231597647656157442705751474919262026656563903617571816587382980751523747178294990950066862101789804276841247593569149, 1053265459793985819546918375917258828244541628683040682726408920690341586372605852221909494432269119912561170502723407043549067448029185420443790667584575480185062983958291074190270569306998739655921162220550893889019691017133826882403689864311625842705275704414167896214804335703368238472512174, 1273603667683519185985100894338796181462292089618617361311716902326008445830403122432386035026161088795820398078376624699198110730951938779278399936103775471862236611300621472278910986603414201748303386437523814919245970680089863466080607394000390156460867955167953877719002051732616678098249937),
     (46893915046110123322600416155548014818994510566718949039593148350196500278054042759908663330582864231552634424997625459763371575383113826434094179268198155131620981570650463867225291912040374060462528371664775087297206715067861964454000552352015509542142747406198805943802280698318684967268685739563273, 17549429416594777299603049981596666755818109553866381443966367444087544993705679884070938038800374345973153934885220791167799962011071965772854397303712784354289559106837874518258460898497056454548468106909799031415332856393199770467388769476371544067664034107562739275279238470253142611190500442977313, 45601543505344962188166221161718295686551982136071990623629770980124886866027792578833116709743723164414472532038699970287370782065902677109720005293557506688405124361868330688392350370730278516784737093026366569183772159711342039421590199095378863190060522606554167686417169023294920049626808986542613)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_45 : Nat.Prime 641990884872389063353811741193844029097713120409074606810561794093002104787748632052127227368165636607241162882154371077772817946796055414920992038977076964794031923600662004002456666311640147648347176012171923665287576908922538216167224954690158322696978794577698785676738642503337800006662536899930099509575194513192997941 :=
  DecInterval.MO239499.ladder_sound p386_40 _
    [(2626059242582166906065623304710688829863692591736261146217216307611004015571026394554885146512640396966947527799867025746748808221454374280309274039019185751291175695626147647739986900043630993193084261146367575725887049426451596198479672165838187173996893189171083330185380789789485008499580534501391199, 2367538207537579219152766260933519743201044461846139519736790105034958729075980363654868304341359756367357069884859848394215262788062583564162391439226081097227570748438286502561964718140132528221732132622818954813768963837535389847069307398362464961720134632618108503364165469026267096886545272421893529, 373932194017958796512487975087748380260404816428224940199483657336673801912069637372240955389877827246901801633135791835174058610934629390525769651495648549109302395461676630635153653691696911505143394651948931009732892126013015415403471095898795211783908570986640795339376058926964488281134849980991502),
     (357832084512731226954313962746487881334886479935166416305850328507690629169739198574837759834105405771510204033065480662303486105871815948183502299104832279684750311934746054503834275301150680051019972649815007635110609888603771246608828920881426721786017543171225001570646322352251409052283234222771611846477, 207679228978098723264726546050279337787560227034874440807384875866188220050186347344375666647585021271361366397092575782815627945168568505243785448903378887623657056826452853601990576100506748731982549416227850241909046895329512754936294673147166652192717330171646920998813325159030402206433041956199953622636, 271172672851029666810681195702675627058278085138916362292353822275459807334169490099961236965397490611769169186694803311660120424111780212122422650262377662016781595314916725440031270590985648439380065499146652058035637205339460314701341875852053716798441651968246763519620220126229048064593180396201296638646),
     (4875230634127283230148688301287000405528604617564124369495860840754740346600623759320686557709073487439292362848507780657896487836992993229081744099315818984111054368182784025590405406218025283455540352433848764984790122723128281489009720654955348287283631264553032321188491224859652044445807960278483915823797542043, 2014768828616681408748873005820779088727241610919684588956643793430105720033484267205269200297026862733422276905925169599381972594347411589929889339706726298002476269072437739415161091072102617617184967607899548646831620284757425507324337109146771745898927891146493268276643557642448080693266600069609352304879045029, 2557678489979636283686519239811966346882208119597734794621236714130207798596316299009461359774985609713044606919372658466607764171496294060624970790581539282204593048285988938483589357417852111744286016742912653736860913819809933531054288493570387914672131917957583052587818721060441349199725695604568355760908938385),
     (1472456157964195099435348030261110158480993395433657355070095858011472717403093192780108319651756047264314593766409107976543160428431319758993101006828158176133097704280384070425896436038592216767432143258408602280578212955826281332133099626867387501360251673949235928066357663864289201228040507138437434115293891107698369, 1316546845199547459893819347206012970379156097857629702928929771766176433477119207102847095697157330042469758972893791136230762434454358896820162627668455659200194754983624011542192498139911470006652241678757357368100917647577908163058993160660044335281396689906237678671133519700398423893279578653235646737079198950324610, 393780689125719370302701914696897501272931617874189398787429706679361806141305324093338731847911782971468263121841530464493654390256042733881634223128519255804811897352832308416162417169543533516810675254397699325390267482845532453305611680796527709483889236627467762988999911812329573376439991173932211182057097795970868),
     (641990884872389063353811741193844029097713120409074606810561794093002104787748632052127227368165636607241162882154371077772817946796055414920992038977076964794031923600662004002456666311640147648347176012171923665287576908922538216167224954690158322696978794577698785676738642503337800006662536899930099509575194513192997941, 69628307153522113030891098597471404430826846355200346651573946102368191871270915890851632895327377554986050627493370572381806230895598049506819737949235030697362205056868906278391262628924730074118502287400968271057434968480813388108095457931781776124011139655415439965600932248425637338347621985320475179198197898829318738, 314889816179329593210799651976114695586541407582545290688089675289401491890441901416737261289276648705703017966120942727333840561766435051044533431502149826026132051558272292933880741088769829755808297157096043107772884181650905388725244249400166865044737341752891555234958591371116064359504668303227021316962943723567193303)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_50 : Nat.Prime 50252977599256264623315652269822335304372510734972153022208211271402991042687640519937762621988900917250534663765120090026468695574658440021182824246239743699437181081881419298018781580028048995728117464163771233907781975843669511266007818171918088774686546125881204567395520831028775810396423397170906630353921318071386442792518703403448219148723 :=
  DecInterval.MO239499.ladder_sound p386_45 _
    [(174263289771531032134885366653139410946341444830080029421872514512192677327796064181493518851269616731942755735057746794092809249114214873936983921044015725477621612584124430695464755842918302123745216337853254038773696139145930034059423441422036569945090992888909029985751539390418512501955647674543036397561691636612900983052339, 67414135594788024739848308318061202922646824908238318223942821801712430896131961065635823342862382721862619523218049626925366640850635825949740523105131967684628475952879228661159022710795420707383001948257081768195075443475806286539767887256410126580253451090875652404801399337852681613928508496053308920156245107822566024419078, 51484976349070468096370019932318449121943813067898887893891318340156638232484533224332804496133727349542293336762334691277467888510114371293459621435260419142828530871565944800551257546037489832541631666561886043581516840981879480126147844343549752191888300637701254214358301798658434142803873673485685909912072124801014624033434),
     (21608647931669847984725785464989286957346339158929923648312191799511891988646711958505196337557432474760901711147160602467508346890162644368186006209457949959225079953507915550158301923473875138970280070421260079407460285362046174808439322940663211130654595934897254914234488837598394117465076448009081435387858238493664485431760209, 2858278965172055647721615767835582946721602228356136650259001905384828985987738368232379844568304604561841330017521995496011328069965873769225560843994545965534280132350654718790789520845085681941061356488147787202387502353655884982267504412475710750485409167959160310856102933965461908277273938575224918385942635734041529079854017, 19447289485319390818216116054744111749780669867711560250387465126027334488752568778329132598003732347255751612574729196902779705938390263508442412909875562330256031944049832536420561977761915184520068998809701711104858699455797389754519057314658776122789606226048062998897938448955907974862260928087796632075263521920613982252684462),
     (586168630375684938266110858575727231834264227516488652520137942576036100933816169092500054845673346391469682095963499267040652702550360624814569679577332998373116032464900421413358049592026518658951023227364345009541205203599544446600647825051114177526445164774976018320637416995971602380201248078073429583608038174460216612758761884224321, 281026659389724800890508094437224748792587254113352637314537035397091990872253607942054946093498006489084463092723684456631952584676753910999341757943789728914188437178514226389411382988727079362504292911666983843752405076233917821248034920207066047379229680924738624698168934319067239114753740562519240820472124771763592302670011446509471, 468198692933062146134819034118211189047080182203941904810647503452525654135375837439267014891051490434023145231017744912428364753157396819572974224046288916623354026339441698122695122828164796805641060320731549043268023811876616700407498608627167554132940790491800852909351092760903251606997643968784968509558665182865268757662171972707174),
     (37514792344043836049031094948846542837392910561055273761288828324866310459764234821920003510123094169054059654141663953090601772963223079988132459492949311895879426077753978506113922296027421617940018589229559799524805161472548987500257240637558958320060546896911624943837565694053029582822758806323435017653261878450971659708737267611408313, 8084239418799406304802138504084490534944466533090236254913575572980644464741041697446924831625039021301323147324587221997637048032171829161117103887424540398563623684215554077942359242282610750706550127548842557827864516478993028815364021952125905027225997265374891140292299085359561476908496077907632205207461349881015671227660865608840843, 5909383930648688632483358858138253974706445461097161431833385814184592916799109242883145324772656880162380976537532185572561908339851458299543536939279817412768564833838670205845350728664907478839939681654235743075288302883083233476358486756116290310760360544829490646663494841988765127695147422556781058845179537410951820841945930260476481),
     (50252977599256264623315652269822335304372510734972153022208211271402991042687640519937762621988900917250534663765120090026468695574658440021182824246239743699437181081881419298018781580028048995728117464163771233907781975843669511266007818171918088774686546125881204567395520831028775810396423397170906630353921318071386442792518703403448219148723, 8999312461387616836513679732083032011255621410918022961202517256543516528221675925265184147613717826865541911854024460102712715788043240708893092519590829152537538274834602463794070271113419642972128624964052593612322652427431727722109015727596202967580563655064040015155162371020689784934922906256485521072224385528801952959723233616933983477066, 44841663348728184820601976857383762881499080349713154838346035475880850706027985778332080069744749223401189260399910543028931129829776906487635401540235532303500341593529411940341208220558078110950928571186908543034472687246639483529419599100228533914245663184938780706068885159743593660493628521390117614265778221929399910815980857614542694989808)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_55 : Nat.Prime 225629419667819502231407605979733360001554546349966440380608324478867613808561959828768341320851310627029359537649411106378658945506887381900297628322602009900396464874645377749383899738912340192911595605664525006128505157720075841994654568237298381250287455386460751817891673091500008133276951160753809787065991177209931494703635665591088091049031357034153031917789131 :=
  DecInterval.MO239499.ladder_sound p386_50 _
    [(243827447311591395952327544813177970896815422086084886463754241088847312539120431802738024241890147250499594188588362676808426110928242750982779063242755236429669202609288646465045060550945387959938708132419555615796849739312598856787139294867839264461843281135390217349978751162444306436606272085182635546772811944592779977359123251186816545554691903, 0, 135630523405585198752125337481448900211279324454971749671433333973360256463152957835143395287798788413841694251882776475028231079439060956985725533048764420349981359774620052074574852127810189804197166464596984757662411952302475138230387418404897397847074405914828658268619713226728194568553300086915901747476672611695737859622412342371464163883162733),
     (3901239156985462335237240717010847534349046753377358183420067857421557000625926908843808387870242356007993507017413802828934817774851884015724465011884083782874707241748618343402891560272465259945043516253406957215651744110816009972709575678729872183051980302337993235068716772396775763765149993151992272652414121655136608345624383239158896157507422089, 3223001663109746002363103478197495195038634672247207215432024112618268613098868483337902849839376304604116814025960876032871078494791355651252083094652085792791278186321875509358676515298114890251067344536971748156523870059709224339933357935927515630098162653506941136546910253957212894919935996869851913135356879825724460775493270137029194158429802852, 1856179712359209595582087281057300139602244549517974924927188704238956438318905727520385836603817138305217765071377342273448846753243117719926832577341014180144576740479527246964629589341330181875867000383960700393012362847710579034946714121063528025094582808340655086976524380169263939136675606871586581758215920942555210619482929365087027584318877234),
     (8582726145368017137521929577423864575567902857430188003524149286327425401377039199456378453314533183217585715438310366223656599104674144834593823026144984322324355931846960355482415993730044119655342507501041446046354120079902631381525999945109260743066680084614241569515620557160454691068369742195667578458140606701866489557749089583866876987928068771437, 7583326609850195954541235277465981632821290461107874135717102682395025963638658981663630368028372915687683542162175110158333853952688082858604922026049944297643756500207436583632761338701927458224458495596402676207445055181013228211840435880092671047488627254038021434383889454791706670380822260053139672664973592143897483073918648689957804435095022834320, 3739701929305073379603992483294016733158325663134823283088207066795695249516696565413675790751662212972666820222640452852542029937780108697575183502307764773735651095778771948767851685279587007700190751895511238931196550279124095107757350890506905860166952405840398039125279818084119331522988265629868995210650987104856807398767961044581772633279850537727),
     (2466919810061222171299639259798969626747223397148175639944548823324086656847236664721614892751648888358327606411946066195563829191433462879669126285480330737359739179928772361739125535304863640273336014304404477500059260491543263445099955370970724412346829824546675918780105317551865481303249594055849827665468983589230966455972988063731321206520143787535592978397, 2389453369340141168236260841149049775726932650587657344702143625816239860975175591251931319287785137056645308511373163779942695119791249021279382515375203314772204406524554878255344183805545280443799096988975005252375952786189354514632037557523449584969327919551858086455966061453288317307553059558924462117077112799064132906302911533962913723745867098200306322017, 1073370801006147100123999765592477237467726614975521148025596540760134744483467422550387341619956617639069143929478489349278876544498012301484800191778085370715113769030916534147735684089730028247924863984866887203306537949356940538691940812412523441126169463414208659954947164664402696707162413496951062396642019673623596452903286456063124451915929129156375196926),
     (225629419667819502231407605979733360001554546349966440380608324478867613808561959828768341320851310627029359537649411106378658945506887381900297628322602009900396464874645377749383899738912340192911595605664525006128505157720075841994654568237298381250287455386460751817891673091500008133276951160753809787065991177209931494703635665591088091049031357034153031917789131, 189819430401252251897801586144593704005443838736564175978681130237599289660563640081666055882211916484544325126197863271299799502352376622635421308490854692060693884087252321054081154142338708292638631966812954929183274353305556986850628209033615656872113942879322134839938691850364771452758231096091810260958231408283749401960387521931204969985774231879389888174941229, 53729199294673525005713481574636030964230822110732122075455297952012125934467567608660599143108363158696590680542024090751390413500872724438837312706651693915223774478159326564866583517827518673323637488821865408024565983543207070584168175848768631395023897506698926402877927365316163787595958513528093473024397409802308131846099990865570928697475758123121130992911144)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p386_57 : Nat.Prime 199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666663 :=
  DecInterval.MO239499.ladder_sound p386_55 _
    [(2131972386441226476584570468902500518654688908460832895156368058000820082877101958422032057140724034114800418271249285544171948376094578871575912290020266391548846196600524174353928468635173411138250427083987634101369499760991501653953978372718075377964421489271418078202485904682350072232854945186966490512617848889107536779686436955682884871069642810691573967405488002819, 1901170013176941392440164215840586317878356112497453118081905542556112977036932942967256604761725410682571054588732713746305807337080569113384060415502426458445679378320750348563514352471721334158998132749300948564924753422267495406520249762082709798152750245896675357247220412726857991650010138928596427927221946250363408358921928236259151944015838077692543742946401263103, 1646317073113263145779503051397941807115640263325285201495473974620843755348305265611203753223888904094714883433854162744983217138952077915832218022740129791384753845337201418489849945376304970075847496883112518458827382745207379827661760067673097024655910842777535299559889100108072011998719634364758248909996223997666233964703432554094916922510757107451126129018664976280),
     (199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666663, 41844876166562424736658028318089599079790487388945779207563615638888210536733953190212403334541232203514024976452538330854278115804665665146813907888454991436484145144307083912421115589440037566719866700067670398225958280066044808481730951522263028166364355647834747753394626120168513893371824645978187200502220506290520566060760049136931420986547133902817751320933025944783782879384091, 179278708370440317427456547312456155130898575715652141701330879309456013827965255386122814012313910232788015383826483565605628631476707193971642203250032309792078307205707904951086831116548321080359485314578651095427287111770902689147998299887206870100095773558745675363415670972267699120184286827174462189497815207264875694239812218471124288933198674500137835244279930252163213377572093)]
    (by decide +kernel)

-- k = 401, decimal positions 1 and 193.
set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_0 : Nat.Prime 2817060451480711633 :=
  terminalPrime _ [(257528107, 3, [(2, 1), (3, 3), (11, 1), (433549, 1)]), (2817060451480711633, 5, [(2, 4), (3, 1), (7, 1), (41, 1), (113, 1), (7027, 1), (257528107, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_5 : Nat.Prime 260456414846425045449755527936298866573479198794279987 :=
  DecInterval.MO239499.ladder_sound p401_0 _
    [(679586942147750059857520129, 0, 671009590510059227931853742),
     (344550579668909744677632872977, 0, 221710965472449664545962784191),
     (417056585323585402113686602121236598581, 0, 143920650483566078044077853569418944481),
     (133980808909555816820288823106438713515663810083, 0, 87273141098809863922987125343066134207344799518),
     (260456414846425045449755527936298866573479198794279987, 133418655009344915817220109240519431301201072956230091, 114975860866204785401217796800629433294515017832885271)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_10 : Nat.Prime 565040549150357987219856179512594747673104712582040517896653170540781153030055883632358144969 :=
  DecInterval.MO239499.ladder_sound p401_5 _
    [(15869873436452684884768722415413252012261154365599080164594342355433, 8883465189361487037313265904580373563089715523125837134424239934068, 11208398956273072993864989745547672939186672935061051309157102819397),
     (14396440020385494402785424200133047068805490328525050663253131602325103840781, 10102432887687865999101920630124843421131325703946556671438574692603465697567, 4221569916010237207311148595954585170369406982695988391232739157063764269118),
     (4508494104672204034372655587838270359960301937426935298797676325227366463278786831483431, 1372676422894920026692934841218577016582795837786903993228772455276128829969487908777006, 3695192964832806648604374736069222376282778172370850834869769654675968205333821576989588),
     (13525482314016612103117966763514811079880905604604235355104337125627680382224050911412923, 11399142539205560793431350532422578381682954622992174875585760173456502459095022450186803, 3172863396357344837385408008154534751360824025353956540688933655755289487924421500500379),
     (565040549150357987219856179512594747673104712582040517896653170540781153030055883632358144969, 406915387732611228998809800791181266843892141147307220085538869911078329748327765062892351440, 64786962900621729599403193194113446433647524864965334537217222445448564182710130761944646489)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_15 : Nat.Prime 16153299123420828924265358321900233641909425593538750475439817038943296472715512490839154451352467939324744290467612338389515287 :=
  DecInterval.MO239499.ladder_sound p401_10 _
    [(406886752113715853713948625459081909763417618524408162096478398999461718448587350015692082636014048457, 0, 189251865497298986558389743613637226339620247145978374658469268697957015298583159585126534814155007964),
     (224080672124065594957345787012825589344909350873762062640966680243733992410855313234989135214927679106923793, 11029492462006863236276549883594593784920570160069639372801225119290508733180237877908519346814493325640573, 63720933583964361007638872526681290485499495325000634966567540689127398940075295306654727214985810174419966),
     (1786503773930948369832175362772157191006509531501348430513510694752244420859014433988014468261176022199950107855989, 475622088793224866231376314948436603037940725063578786467737665669119509715546916526197710785020818292258101955330, 413152620050234163613658458356238604781792690040817029755558214818683710461110132179065499599222639744216719156112),
     (60741128313652244574293962334253344494221324071045846637474487856284963306625461728646321191084003590833532508536357, 39270249365606585103275242506671170990708142266497368027343399572614658676993362855336313428972105982473033640260655, 52067358414221352226461617415257768948685144030628923797527878525684680899156714337489763260582088192879440915942568),
     (16153299123420828924265358321900233641909425593538750475439817038943296472715512490839154451352467939324744290467612338389515287, 2012064971912389134861159332997483167978386274339269238758903316981424022527764335658044091194157261214290785974394052658076162, 14354304875587095999754964461777327397882910373684660806154156896000166249822231087914848679674642201114336401710571406997551841)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_20 : Nat.Prime 230458674313505875696015134184135347825095687866175828343306793195112355220871503629180984427745392959483240421556346933086479576117857547 :=
  DecInterval.MO239499.ladder_sound p401_15 _
    [(1583023314095241234578005115546222896907123708166797546593102069796407753758012769225588458956488062618547303459287035862361549379, 204031051432106781200324828556666601050646361985872517432876540572876766290379237080093099538737057124317028887367997929394128635, 821794057284505684273448197000101398302269996914421739572270703479946638324302221378498488526737535326371941474340549995978833549),
     (17549396460059844326531764710945427035112373428737117601531129545771293338234645126406099225102847612905646784739381551059808658042539, 12081912147104512279749738348979530532844706535879466037065480808989857733661870324875446084034598011557667783002104196057512261311796, 14180234184778826912434396304237277163201829228898105006917208956005416449083693301689405280107588326917154096140288453834136050260494),
     (122845775220418910285722352976617989245786614001159823210717906820421099521972514952137510923860080251799935870307833319218041295038003, 24510048413263282696488259863505448846885375296973702217807799693520432415986964351076266160730951413660118706715694456804730396907143, 49335316471885949216440731930034680672776006001906364092617570346333868674809285820596601339191466111378937554229213510378748048453692),
     (32922667759072267956573590597733621117870812552310832620472399027873205921331733157531581131073222834194934682480519481916348497440279551, 13735071765862723579705183537596415849546526590169264993146338782710705996949210167236533381995403663692906437469757085834492347709949059, 7342470486195789509153032635549922996614390214058485445376468250671219149222546734774444042703165728009550014273407017681512704854318617),
     (230458674313505875696015134184135347825095687866175828343306793195112355220871503629180984427745392959483240421556346933086479576117857547, 0, 167043162162355743546833676412649725998694103853872869597450632656745659973410744624083376096326139460207973275049186856564993814542591327)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_25 : Nat.Prime 260106008472439729066716036337951778002006542850241018663209073652790793845489307147913669131599969641791136337587506923345838024523301918906383118748047499322615553998879225353240767769 :=
  DecInterval.MO239499.ladder_sound p401_20 _
    [(97202432920150252881834954385713198207058299368038959531907101581347881143330266736243355001621642113738305443624667094682547147463519097007460439249, 0, 89043388433732541822608916076015197369288077719501760180436863714559658321965107842304986113800786663115877803240382483692543847519493605375353299048),
     (42598161654660502764822174415762407972939310934842584294009587770303743780586712060550245868323308486543696533316615997114706595193927050325366943506361083864044789, 13588742532762364691114990726629091865726066726754850549032777964614735828654073773126253847835800880722767520740888999570144050551411398979375179171190723764773834, 28712666784142644945091862590099221373926847620621882565361750654832398876151243798729248138296358745662029949632186947318035993387957142636113577834198376998538712),
     (808513108205456342476324870411170503326388121543312249900301975880365056955535794910851500191469439543623759697794107490126773703623526046579510240306629904902878288329, 723285772492999026911674572960268330082962521987160960030719079631929309402300826366131192911741527493299098554723195011074413897810624491931409671685952186374489345330, 252968921378929998255066026187612644073507708781110503639339782493725083082171234423842275184038705322169446379645503981093755820698134267451758575377203038904749891550),
     (26327023744951501307839243990693285767690754791262393262185605820753886443881648459623353655584441826844321584765971751072900724561105010271108466695697349389925458766358905109, 6678472609757145857623228403341287672768427722268588936456610386938755982539308496696776345910386671206495678819092040006276683666921109233303833631298278996611060023461614260, 20282304565961170128097518724097853201711589668955337474648821245488442995146156937046253709785711501476719602376917676797369179993831279524451383207571898535859269090475582247),
     (260106008472439729066716036337951778002006542850241018663209073652790793845489307147913669131599969641791136337587506923345838024523301918906383118748047499322615553998879225353240767769, 124620252826832001297824282953520134073157909011752018463370870900469514583506027649685931004606161781497810722872082914974091693532736223802599205807741758022928329576937865721330788468, 20615689468265024655984936935877113473463428969784291404786125856823880593861774286185033910458436232798023805800628240639107108329610267495332057915387139540969467439471079321040149349)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_30 : Nat.Prime 815242894754877292354043802525247715307775453140010673759824238546742696348899916910254907178749213620189162844375569856352277195821330818867965821582968142807884297229548291807547228346248270314159679644901499057379 :=
  DecInterval.MO239499.ladder_sound p401_25 _
    [(245223355217296680365080496854959753141168923193758639892899202315746556943969915120228382320580637913454570441617258491765540054493835438004208545145290893221539358859813022251893359916606282249, 3157073300353322527654991653796452005613878391264672336618080356380893667198605399968348923449615751853179454119262760776226302423825015773907497535832460434131453876536327961846837298725000219, 194736328985080634910797939664010355981104913766138832962056648461194416074434259625728656473935478983617688878048762886818751172731344472782791910707953334239641215822264699390301988035328428118),
     (2452233552172966803650804968549597531411689231937586398928992023157465569439699151202283823205806432621949530450545016168659496360443278429263477453214991199862509827280505398195733213424788279389, 2061149687355463777281259948933358728368894209960103005473878240607807106266827613319127034853362520918985161728429245609767778850253666119485414302844876590621271040196988709595840216518891686426, 1336254447713744801643328527952714067215342488320978632592522018031969878551567870409902377049325943791476410603766455537422654726862806678319370506646073720531416696195761323136674109810238230959),
     (12261167760864834018254024842747987657058446159687931994644960115787327847198495756011419116029031948426928735206851016478527977347575195934626266303097796877563674875499889353489815738260177285037, 9054690836697271316986833884519138913521913948005139382414346224015950322082937338007560683497707880970219612273371799565715608141680872243688164144657187965045593166619536260023538835669769448703, 11499859760102503027892156774999301102483429359858467615784609269156870290562832603810060622385587836800665064174986157903536161939545065651218073621061610232894776347464329745431739586480574028867),
     (736569495874156041859484532811243880806077948957765987618096782641493366053468838215363120622417342573598288525965959074523431515389424964187238751376394842768723246188646957106978912264531930606970883567, 0, 703912247696835130905551798691523476756967964333791659403182930082492502868530265952697319113378363604038100817479078993350918604591104173262544216096524285983423287728312380399479757684076441562864603777),
     (815242894754877292354043802525247715307775453140010673759824238546742696348899916910254907178749213620189162844375569856352277195821330818867965821582968142807884297229548291807547228346248270314159679644901499057379, 154238254528032948297357680452531578779598005974242072060399172540802048391772414222273602941351700168803343562313470487843784294522626068887573545387844151076034119000651835529931287492447629002375884854934480548431, 250253209268564825765703161596723889759678541974583426589735202916722549586711267339492695131417063814304768756790409874441550041472716328356902842893116449125336237956685195982684620807169414475811866993381756800072)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_35 : Nat.Prime 6853820086972722313815255738651999019542448329272162963707883315027233325220416601121934891447545049109337511461893723628275413887221424471605039820570093313631762004241623248911093505449753362353083412844982696168426253092764176478529 :=
  DecInterval.MO239499.ladder_sound p401_30 _
    [(641596158172088429082632472587369951947219281621188400248981675736286502026584234608370611949675631119088871209176806935394203472110650977443133985095078228091724571223154097596624584556636365739704513335680585711281251, 372766452359923216099841560517389644439044592430896118013868612373916481316239485068216945589193003515967180485302583058634629962274386759208250685522283619558527866235755544422372130890268272064110208815400037112306504, 562551351888310532843233561914858966620954711744861870446698458583887981740877586193859378628670242173449648144547388991334588048336300752911185812817168579650881760433664206752168279604538929841091034281645481093753206),
     (146283924063236161830840203749920349043965996209630955256767822067873322462061205490708499524526043895152262635918924976088050437122882972171361492895375619469177197998068791635048714688723425281364701663765339373294358457, 94442463405352498452586948937029559562017370691773727447527284152344210768899575341841853942785705790086246622384474112780774022491873583175850298941006703058740750640943855281040905358766729381225238554831077421507524131, 111546928215068339730154611010372726518628358718471041626222549872819044669404567904841666672237543211663147501990965766382889110986660894656379530051511503639286344392524771296502487576793762184011905241175671964790937624),
     (1294462201801778962192411868617136420999932825445134243769436011211771062140428207612320281746044751172929412649629788917699091414075338819539502370118801450982227767845664556351625326275432230030772470738774837555560224517794403, 194493728153557824203078292671473445228209630503201479829292769712286385052193970899049005659128923461375832931315296199001346376423719043521200590665217697648859817468478057207707508879143983554180108339177413738218353450961, 1275002974350479381345669730465631453517895633392914462818909621380851470204916787308234684914153419632541531644088930912023540839016374209709819358765121467233815877207557317561133011912355704755597408895030198126815156640429166),
     (5177848807207115848769647474468545683999731301780536975077744044847084248561712830449281126984179004691717650598515596715652058649693175336550700306477487181486451376905061987477429250360549418002794755373489109984007702811249391, 2398672151754703129376790820206661431216288018930602503895270666455828919067484312205118374412791021464726913953382819687369760403063304881508363007831482276396225885433680568814526125844761895396913272312873277509401018422102309, 4364695850783531373604072460584462857573417649134567997096360711212865389974583857194506159411521958241034037924214877753940877661096716378732320196349967902997168422976176001850722564946598123408306518784842048495839629919937671),
     (6853820086972722313815255738651999019542448329272162963707883315027233325220416601121934891447545049109337511461893723628275413887221424471605039820570093313631762004241623248911093505449753362353083412844982696168426253092764176478529, 2238835676184071241111419946894127056439505233653662619481667439948007169274768219419399137704966745145094000895872311831489778145292838331370341477975439036427211287799981101173288576764222200016854254971370165813280839086636029609479, 3773011509808804401133434597266932202337833488562655157213771573360170136474956061535280351754455246380001796349757936575800024538326723207838535277431963326966556668456989408536240708797020879240773642794885033415623637905874025520217)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_40 : Nat.Prime 3258000615188837564685283240278847536365690759395806301553500021244773218388112283543419652857540008890753929203419273251861325300125469603545513318366404661836456903993433729051190249674711772156382926454052980444115253236006821665958693239671823021558194478007110757455091 :=
  DecInterval.MO239499.ladder_sound p401_35 _
    [(27751007089695671170190605666770971391815172378210609948419222353713529384979664216149603896612269118102786236044547990015720414203211868368621792651830267412407796147486371603700433744733030561251142575509960244565989320881463017388308211049591, 12456726454350917874053915617206545362240551171037142693521529165305505863080740302766293298925212332595297259413438394259802753873800288740489647117785450866795270121768063412956068228895711932608929955650287131114685851552721379608048263393692, 22210324197921615411141259499144279430190592737382797803633858872343870527055809430540259779387501882959858892061215331625022540969312583147247012476230781274600046121653564976311822507612255189517100348901707719237380216852338729631861595267109),
     (3040705597825044385788954853513762106372580252652914742658242612518745128241606787827728248555702939539640390669637167814012394637912492214143169037750479226340627145693119410894477929828174452044491707059792481474030843110475782467910103323135820467, 558927549664393813464505644798805159794384589574936169371459493959663112248660129255032456837064820349734063430808297593658954860487110496725068082540131074798667860501370977568954585506134191746081804570893165468258739394706326650320355609715143182, 2262855162081671458791505819971242775539533863574631862745103481495124371995714776084188781842369812405144746523078656282590295565822024787771509428181819510552305265896579531671667435403647311600340311344410506839669258450369756198821680273870454175),
     (630659317248266862835435096353701428195513022515765078850327778804893431751360220686167280957264476150032866837183857188934076277736195797737745587687464837805445605719455503683117583519409190664801786377681505436124998615214257745722028633254930155077093327, 220870857840313619683612831717636077617836918422954537339720671927093915678896400135071539444406802363982896903714555711957576055963036543632918974056352032442698377851446703343459688531347440815790020418200449840506980833479520549512061985704818941686279631, 54833772643677281278469445803918097741033393300708696244280645850961909004696645626133246811222556832407446367930356411321412186857453762999541879245922182741397846928634780212148892807311292678580693355263382614219880727484013825814253204600077265655713857),
     (3772604035779132373481572746387841943465558900689306701682660772810872508736636840144652674686356096329496609420033833704203644293346606968497661292993594350190338997564456623660171611222323198198947657509090250439690292619393426893075845010742585457876786629293, 2781343898344999326318772698593254039194769944068827347718601711385522379648592543682582916664487716733772385356044157520311980920272632291056644429136160660751843383989042407310391823136401583579903581096565190915203803556321665943830690275314270484637182631015, 1374494018663494213799469193252019747282516609742892716252872962361834830390544849992631839571448346722129621678296695432256258378800763540980117952745303410446793410997141669151385348851647442237109944656927413656036326744298612776049405004553077440126058556505),
     (3258000615188837564685283240278847536365690759395806301553500021244773218388112283543419652857540008890753929203419273251861325300125469603545513318366404661836456903993433729051190249674711772156382926454052980444115253236006821665958693239671823021558194478007110757455091, 0, 2825011268253280982073866574297849091214688513260176488026031095031063815300029842139261705499141357426380018832849664076427083018516186708831385216096622617266593199835759230954983497362437367401382461161707179002269587581573461137444826747263461441206165176375130197403054)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_45 : Nat.Prime 343661918795651428134374340057377330749884093142382168548329024713095897966364737317354959355803871432466660371857035783754272479764790129229396880128846558124431796423914579819532622923574699725683538976815040674595772203557623699500458426254262658511352109643232750019768935257413862342628640519473141217301763926117 :=
  DecInterval.MO239499.ladder_sound p401_40 _
    [(80844180391324729205466158532591615873212459691113229169644722541668801145423882445123741806730682084995585864688318407177529763479602508639419882800719589231782575963603587375673087419106732697960261199507899452050103499507215936913793761054528110361621280590156800292809834123927, 0, 45911992453330841300305516865169578299076387304819512837679484379836880491805006300720041232444748751262043873438392831204413841794028075626489046707097349296201127679128949199617908387789742208295066098157692276608605085061470061762148426981154603173949516692117783976038479488756),
     (121508803128161067995815636274485198657438326915743183441976017980128208121572095315020983935516215173748365554626542565987827234509842570485065553816861138037536862993757081931797691192973289554981096142402372249534652614182319371038980838000999487389515247749562536062821668130411883, 112044020401906711037913959014061853277189291880387594319337055211995760532147817724558228416607718730411256956633569500686392649359636569840253543545894548854419350657050777948286127374979531644027006728086705902815453431994070888717482598950334890751233883478696106451436849014153221, 10390791072872041790270394433087761630923646162872538834920398223898286341228938876905416760478368111666911075110773043178298421557876983856794179998560661455262200152142969912803123681466576448245293170275051522842986341406236436709717175646773151852395328453339787818885781205271405),
     (970614385037403789888731231426404433123994531854514116968622945217569788654655964102007975033630430583559897772571250668334385742327609120358401882878137368269131550266023903951228405627753975674242447929254509921318999558333814848299066112255798269680928695883183962511437222259947365120949, 940930982624403362018028398020337347656217655880656120399607099100171114957814329683436387695624009640228808303740435407556862164212313451387972233247936713281878974625049974114823745316097914369662234296964593927752175492484568761290847951729847923932560108305385249391010217815132522911124, 414438568985857895305808062823366171008486470414990474219713088169847308276070283141174552566622069903304764104142584464996824152897347676160238585211193350757388532403128063243653096690577611170160347732138248354461275924584179823043107303379640094389526745259348563974370779689025509246528),
     (64890810892179651597180195535219854258728784930105694084313444704670059365162711717976135300949254803678107324179614949001197230491743281518338277560851592992269111809795743789913294153317555729095494055635310968585139015760610281592342622890193101762749715072157381940071560440768185639663723124755192599, 34357469869530073168203696049035865393253249762641558991804613546228479720140055520858929799653106127492664186419855389217248317847278826571880736797145142252699323341288559685439752176236493343479713384561836917945700544361246084890302315892328018483975693332642267507388458589925704690897913584336062712, 32294011451728047566580504361626233014410849450860751397536815672848020025911315357813332901839549466894393857728391456323450742327625416618369060862299904339168480701913971712785995264045100200215335005834342105076076796377975602364584438360863140335414012009970280700012982789715274442615226830214837311),
     (343661918795651428134374340057377330749884093142382168548329024713095897966364737317354959355803871432466660371857035783754272479764790129229396880128846558124431796423914579819532622923574699725683538976815040674595772203557623699500458426254262658511352109643232750019768935257413862342628640519473141217301763926117, 191812631942363632870257328459767323632661457365336149171734373299950386463430619222274586522426795454602146880139038012754003335344129606361216690865422244847177715104070965192154372341308509771328697923090522644842202401282037670878606578003013601868112034935319881402637719121760133259610438459121258761561511693265, 186678671991191873943471725385750404337030741665119822595317259525237001810434010936181835363679318712525423793264312327993646294847005260279978975750725852580521801144350212108432179436834166748290073939176422060072221013538637403187314486023817937918898646734439961356420292955488174051996126124985949004701402987966)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_50 : Nat.Prime 15220841345237553617677795657987603591023504923986089059844195976791318926190876266804656602253509793926921678221225066909677306570743725285538133891842533874823812879717780157038781986769701075608108435051105328674828158437556693303293333784162941244734730369634846844116547522742719738347132488291285824132870542463396496146790383761342691767 :=
  DecInterval.MO239499.ladder_sound p401_45 _
    [(16495772102191268550449968322754111875994436470834344090319793186228603102385507391233038049078585828758399697849137717620205079028709926203011050246184634789976149664212838372706788779066830409101343885366278302934396698300930250485551397231217015885322196079579536639840770359862205002128867001982859240958351774906459, 14930773091776797978276630561738906186658753930956632651733234424451287846160832136028090267467764421229463646618326939289003757826626368052279994583649286585185976677262617910387582035657736379622150444804427432764573231049705973468879282808984058924348434964904853220035061450702254308649308836791148564378508918548956, 13487199079103423195751639263265586129148975999761094009809148391828177963694456822000931228674366738943888629214366384177579067926370580259126716788669046332572550435209634220933820436718047519694209650179317867395274644842127417894675289281975246151774796714098020969729528423553660749510186180896667329637572900254856),
     (964936684889780445127121347007824528298170555797925791907346622221628367077142640357567793718900956639051348725383159929911516302863415843171334395200816396674444290367983811636215454984397449045315164617112260882383510196847438410009612724108285432655730452222211982262685574556906790087648273879789907497882307989731035571, 550899897726081588922251861677777606209874284510834812576883110757543447887962120964264205870482934507460822623819933444963752571892731774687551081563641507367557556567621440704227341022198020346460882791782670895732685697546423278988852866758951120608213545713310127160053116355694848948713178391254846377748416464791345368, 740016734950618491529365987058018355251996719706739348219545466191261007557885594904084874487794957703563137110863986652772209825310243131118462874159131631188562033831575833465994007218355850263979331667158509736413207198688364050514438515092901140203506226925310401790247372064787090049882774873504246091213436064050328965),
     (14405824342057019850012988809344743848526326754178526736871772286368435761402910666342768004177789197621123834310703192242876596810366877784124824216864814239519587657792723172534613510486349881715948481369595351853151330582011834943988655228394955086909732026944145047326441168200560802788818501761382808664833727154197914363345992383, 6203210814983161282209716381140299560663013329154406069626713217057101552932368589571130050482956371753831443414361127632580698979895375691546190989029405045325879848111605521787889459522099762064012738143275054741109179355051204104485652149992583955332990962546759136994684101456019284901692077108179256991738112697154398100625185105, 5824463173453335101186566941030945540530969755963942003543103696226528844417831151158817131926043922449343602027612755969604802831293794287316802502722307276480536728770237227211547304714971546873802405391042528859303683380202637883925180960671389926015200477111768105760306222403703212082783361637613603810372221515358322224458877353),
     (39027798321121932353019988866634881002624371599964330922677425581516202374848400684114504108342332804940824815951859145922249504027548013552661881773955215063650802255686601160166640684560801904438853954048677781162632242368497657614696685622456953934797703708238903879803732132030071727466316699289885832653211905482151909298026516889528853, 4486971564186043701802477920254061116909671836751739778086187339794273896702820468440307762383095094299620933574465184882404577273095469410275961246608205777611518209493974164128418775152863082350049107304269225544816823622002398940398133034499538848171886698802122320026430175425794393275952467345987091080620896400792793100879645241365888, 35258476180200473109879037872563026649211728062056376046719676750073247141813633743104596179103808333006731969557196377920436465818215698259346068653400941206128254317451337425596468335365668742020702941201788868270158902140704150696016171942911827236705930164486325951952055671931460381259253265357949343793849704943435883709823137172057854),
     (15220841345237553617677795657987603591023504923986089059844195976791318926190876266804656602253509793926921678221225066909677306570743725285538133891842533874823812879717780157038781986769701075608108435051105328674828158437556693303293333784162941244734730369634846844116547522742719738347132488291285824132870542463396496146790383761342691767, 7179663517875782598347896902050687976185778861518191453957444423023419335515066774652511995659938458498981623592359398242761810788465299230147629593143277436566223060965493754880309401238300367698577583312584782245716998149533099053887423386153472212006275695467505484413821898925238000027675638266690818193249223388767643420022341912415182722, 4437036314503220483410632688628635065811428988841216976719631394704444063205020900435360304681721416924458121991522065858404560198082413300112267943145737833361373472977628210689741187571582190402720589327625052104212358826829293177857471151008835825697381148202217439436368711477387083223668880432223615831693441015951556755563551742109867028)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_55 : Nat.Prime 156627703988150093699954017451163003310889874094360023407581897510415918403514371285075915624499291193793897446326958302512426953042431456944479103562895858413754757925553552146038577917819423779972979190876704487973574890879112670591660020105462780638605187443226538199799538439296549142735826423039526033214210700539187853154932200670574275076536894568378422691235872507213 :=
  DecInterval.MO239499.ladder_sound p401_50 _
    [(107748335882936642059541115462894245820855391356897524454637063319705746678505213092710164087352595831208678560128052248653605653214294831296324449820353297299877771375522165717666932635202566812583353766114604628461644229648923080045779398518808707428718669397382002832409886410853036780046532592199085094637640181524155220497792793753923091580677, 74052435088030167952866512257837382337976146929396611871958731806535959536451538289940639676509760459759266282637744800689702328557220868496652091988052049220438235670089299031505937724484387097131036268648489394439924274243748766340364134340849618066259806031384040237756663177432491304802990939375109617429852315798062327687444829723490295202775, 54102374660933918973945027581246620432850556286851403266583447773357826368846807461485959814613699224780468261197086333072913250578835890908144944226502416429024308627310115875301763367134518766686773912358939995231916689072632275295578010527104930437558174464129233514946380553152655745655325855740422394525804839326885944931657795966274266377083),
     (2154966717658732841190822309257884916417107827137950489092741266394114933570104261854203281747051916624173571202561044973072113064285896625926488996407065945997555427510443316698977068941362529561660969257270809240563965988984985587590126426839160418525721833092759082350130375014415916274344200261160094337863973235583239470700805321993984101651761, 1954673537518923527386328776450598683511019230174639428404475009205207021417640464823756450587918456948122121383818922960398144538284841901571143480757473464339916919732431155919456190161587214234920041298673660017359693275465457766250019751374416770156552598177692457631831033596381717390596783785579029813755520160434792240477467808987961063696035, 1645061834251130766799606871876331020105814073911852188727693965370779538472806232913163839369503718675582723212761384236342491541184549529742939838113535335651386883765017489706983752877020115107829354892940159321560074221058024284463888520229432341273416909859076433154588044555459653718367862021679867231412980403274415246549651244942555785799951),
     (1689635720771781035220132158375579020494875970499057359471461585577583657424698260323483227726005230768775152435651805959428322191047273551325818622104368861728512036351673162936159457578820977408049230551088411275264603695464831246359954110654177479394648427379103888336492592337438167053296479986197817397856442305732101723697499065236985904612109822485535473, 634559286154922683523368208546063107014451570073785647729208103748288813806729734661214718599516718165843835779341169193176323909243948068263208387954947155791878322067514964623030556219043187453617045013309707693466684142588686397433934203557451091549712701632544602141586585858598118193014926341896918113239985917954412605244093727504214425015416835837394357, 1157057998180884087723061244562320252364033426815478196851434159358713388491086437475190541052164752555488417734528887538389665946139364678957633189737765780820512968016358986622550012591107644462810465440717611493604841596768067459370635880453906973743599289148647097235044183752298947669337889183474884807468729221198579247355190247498254237839406026023956066),
     (47477327671461077205199762792107609369775651438120649714332190818555901304490564196749292399060106454620763093763855199306585920897978616836762383620156368115718326136875887282824667450076194951304326212085448720697280377453429471646967146959293156167020818269530743213686687727820846153070324531856822936140834454848335950077955821888448149851117249179893675435944722149, 10593750065111144973360684580340087836174958342860256558627628613441200535989324726560698288669926103591103503797421630187275948010149918031316102562126232536282625052539547192457237934879871095037939212026135109752891376651816064034698232631102312516534038959049936012072482667872375461994793362460555324823109744846947229137417635100168658645182548075867487699033391363, 14883169286589418453545936253365741607176916474612012624179862012573847754290582054444761241465879329587367258191629761907253590668966135290482480364006945184526976677092546842675075849477392239281278813812549874850237722152521973767792590111496874242585090091432599267561196380049983482133695238370973346794453495873814034651405945367560831440990543127709169682689621846),
     (156627703988150093699954017451163003310889874094360023407581897510415918403514371285075915624499291193793897446326958302512426953042431456944479103562895858413754757925553552146038577917819423779972979190876704487973574890879112670591660020105462780638605187443226538199799538439296549142735826423039526033214210700539187853154932200670574275076536894568378422691235872507213, 122771697987155529934654584416243930993734364517283930243461091152738172642010212130495200496065194446990805956865239579011905396425994864905718346962837813535709279811038669574905263032228964979415228845150970026187619424399433378075839843858174444888551031514767710021022183081327305530595510940364402311061548436465268831600878792919678416105541170351894973198991545715324, 23720530048377952116840211983493782558469287049539802268606935467675080115834165426540396882032889172368754302758043307556243474898800522508466071786507640227722883397849222962646975607083448475162107864983721570385134851011381745392489617845380691633121361290618035832849227858594548101224053493638641350155354036729225150284968616397375690865332799335938346477696693244715)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_60 : Nat.Prime 1377771042008239070831209269643570631432468552375966161943208277648420385500337553905292018572353646271062674804700954795332111709676086028023862994447582700706796544550226643336410355327151733924856372953476816934927266174758102000303710016594580827156923470636555454523477616323857296104309277955725771477618742950492932612504388677515934499759245041429630707908245886155385556406144636486251073 :=
  DecInterval.MO239499.ladder_sound p401_55 _
    [(3132554079763001873999080349023260066217797481887200468151637950208318368070287425701518312489985823875877948926539166050248539060848629138889582071257917168275095158511071042920771558356496189510916095250266882899124249411494856715975297494119794828424162024830633092836733577291036586580604296406932388800589525545342560223467044030807424421847182252885910908619063624419377, 714358734150999857927230180803674458629833755434166103450213991123825227044919931594797125132750528371896489997378758256013319861438054214556918702552748942859833298676992328527827508579884933517235260401781093942620391285917944951309708696567717329817979758630157728638656038596370621787016085985848431686677694850307084218767056551083780949371113935864487155433717721144754, 2355780453427007072818005980177549513099186251612541081153810948496639290904009998340246305998376599794654913088222721306567822059434805214567783850853525278305913628584781844731012761953625796925551601008506554253065938509763915336294054606024517695119117387729538215340106989351118021155459284096038059674561703088925801723516722772849094960965696679469662500255333752159802),
     (16128617742182982192723464947129268489329328436691868350149937694891604063264861794171333800481757424974979804325493477188285630615237942826651327430787398163359202853416213749489726017596363245986309624687004636382699714120321780438852553282198675161720774451981365344607148952962172820356616560452588435462193164467955050510989716055263007820850528797059667253615829435262218965481200465353, 6571876749191837452361661515680741490907411415089764390969529991033118190117823394007927982125786266361333152016205116178782367376559267780149449368463050523447071690526225421096943249962208127536389166581931071012901071080331820794389733578449521560067707911612313623584454062832470703865822164990418019325120931152864097944557690469117781236663215489902249285380804164378883223104324440496, 7343909184433194389583540200549778096443069272433303308756556340131613412425174650907551559435533871356602034829039135162167117114852983120645793183539712571743484452050623276527950722164090098890015475821533645576846577143318962702858855269666112356142769794597697915961403169962470628909566760562308185648123401095623520508939520333845962583074716083284885320280486725992539454196448890961),
     (32257235484365964385446929894258536978658656873383736700299875389783208126529723588342667600963514849949959608650986954376571261230475885653302654861574796326718405706832427498979452035192726491965370015796286020321418599635010535820781575325875297364467574814005046576575691901408738893083546138531167959027251873079119017229265443983937761789594228833446074910473046625874459012071027657177, 999234988810903853696933288117170837656331405815137104613804801069681671458832866267747762549528951212792771964162454805056035414848941230326466726715951848951182370477659932623066593850484502236416660242419810239847269759720214647381642959986322391375118824987408233620788593193517027409458878485079384837785190658095909231576340470037482569585938892609225304774373291730052993485391183887, 24180299042360892780639354821156573239434630149276675888191097020571365505857123269456616666518347864934213797487486554932924074836687773996089561944650842298497059372703683664983853161484611441931372061993367650682625996726384204326930178212658119429205440269466852902950605153934677159105244533683241079004762344041972344109683496644002298646853864516044362205689965522934926427865698256687),
     (2451549896811813293293966671963648810378057922377163989222790529623523817616258992714042737673227128596196930257475008532619415853516167309651001769479684520830598833719264489922438354674647213389420082847288540279861009032162914252518797551350460363103788719785547966140450869057561236033983529243570519260883204335219890923172542678206791063591453300503600367077044994348507280762962693306337, 1960494297839374925631176940698400587853985205501083012823008747124220283519387949603932521500114199276794527390851791754686549731182153490607984109787751926478079429250751090147022703321955174471201743939433446067985824325647453879125233225826800737021664655193708645211559479602786780217744797319374644308783557059965312393243423069956276456727977557748445363011758701540184168969617752051469, 1209082653309026444592961645367120842764852397302777222224051698038417954247831696721966331351362735999236959773301538200217784077125934296747463281780256076275695330699618203125117529933445147625052930236180384761218706005836993743835606672337554392294630949079322591166655526778272278130602636818303718152596114222579817370393821011946533767192072676239512582591886834055511436150303691947549),
     (1377771042008239070831209269643570631432468552375966161943208277648420385500337553905292018572353646271062674804700954795332111709676086028023862994447582700706796544550226643336410355327151733924856372953476816934927266174758102000303710016594580827156923470636555454523477616323857296104309277955725771477618742950492932612504388677515934499759245041429630707908245886155385556406144636486251073, 248557022175124890193565826145691392503373434490576528662362828720593116312102254028095258520382940772031165325684718546614832397657261276489883738041402540289383681391065142454065117016925476278048343069724928458825323493919695791942591208982929877271160048381014110859438139017791236390069058982312476421420359119284481191195640001854574330151993668434219964634424263839452140093830608504571488, 1070260960077758065974815940074409744737869330670110550302007595745388335314289605570955509286229211560022975552894962206747536614146967652506336491141880729206633616029810544238104916966543198417844587447441857483652036251613594302621221051949612533162497969272141358603573709532777009821818578297938726627595273078493349447773281470900161913798529596120351630666905220441260917681385611919732494)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p401_61 : Nat.Prime 199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666663 :=
  DecInterval.MO239499.ladder_sound p401_60 _
    [(199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666663, 19946314588490873436572688727997812945551066907476016713090078948718236193599608675569326752750595375954164723164000000162950105468744040941692921496277835163551622752310017907836970375199069775543035530266289911707012915090212374697124668498081075676663151813995245906551551523766519792712877873022951643332798343750669050662658377434628342098803940850122051215051479702260761722059318609700711212794, 61367363440153477984217619719061720016353200745154663816195119926584016408488795421873502821397794194322069959160701589644393876297655405010387405123710147339801143702350937995232501917579637821233928020819111862775475341605927065720986637095946422067533067136823131687072080952273985311142100671137680279286412749709764677972822288591146692217603579830742514982108380663897869831325332167415301089729)]
    (by decide +kernel)

-- k = 546, decimal positions 2 and 130.
set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_0 : Nat.Prime 1623749307499873 :=
  terminalPrime _ [(836377159, 7, [(2, 1), (3, 1), (191, 1), (229, 1), (3187, 1)]), (1623749307499873, 13, [(2, 5), (3, 4), (7, 1), (107, 1), (836377159, 1)])] (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_5 : Nat.Prime 74458236360393724358732217402075901876234587740086864677238886557 :=
  DecInterval.MO239499.ladder_sound p546_0 _
    [(203366616626924727875499415679, 21645790409430530564987755506, 54962180218327429755697892063),
     (24156700189412626611268721275307983, 22121249284720376059588358038424593, 11229289090517077514297016399239087),
     (58526341657344015914413096783364478504143567031277, 0, 11057421511531461460539139875241984275448257157235),
     (17467128141292664205640674313626281108642057845454667343, 16911060958666536047917341404205626206745974098417516151, 8086659234336958286342440228054199364829393993932996652),
     (74458236360393724358732217402075901876234587740086864677238886557, 0, 66215802080876165478622583877849675795606381943313995898719137436)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_10 : Nat.Prime 12814866326637655058912578355539704279580564505973376516441648526036696597562755080589672747153 :=
  DecInterval.MO239499.ladder_sound p546_5 _
    [(372291181801968621793661087010379454165902510850828546269159433021, 268142658771791155234427155861021762474105288770321275393587237192, 165022800653955024706880987949602009631668927885428270021727512683),
     (79832091294090966924506664458259389546590244429812963457664107938811344423, 18034989406426750698664478986229514084748673365495295433021456481991437992, 63495506708060443995296217446054676745089543627316027620816430529678131133),
     (2654436115398343937980941550329930226418165739819270870724784841060143558944514951, 2186533898532260449988733071153470333875471822698535447047967968226917648624732393, 593042520963010197933565761136362380976136377158522764637617333643443317841199074),
     (1454630991238292478013555969580801764077153349470573647381470542337476847278349429037, 1257881163314163178915839802586001700354643900467420329561937688607184440249646015438, 1195617772525969513089180727023394356639985520186140525338121093843179350820969075877),
     (12814866326637655058912578355539704279580564505973376516441648526036696597562755080589672747153, 11132595051865606372023660153879949351250495061419476491132993740909570663736673114579559001946, 10959200879426591826250681635941319430528690035811467814436615688515582825128692499353279764121)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_15 : Nat.Prime 19650249796410781127841737891757761528784810480110022497408887583016924244416300504172783932445577274531818749943947277056216631 :=
  DecInterval.MO239499.ladder_sound p546_10 _
    [(256297326532753101178251567110794085591611290119720126122192077035787278614607030687075911473529, 123016113182505499716078746319862766882841157866528494949368556175543467562130358256582748904739, 23338836042717808819780776572787976296059083898819025679707906404271536817978075330404049035691),
     (233102162184212412768518622035700110051484876752595771519546799152621595465736569160520746311023106363, 231814298422795979821545326861654203499935414081965584111497019858753269365266865287297170629801144569, 82863096006207152718625078890498174446346480334723231429934980471804373860436363969473096652252954645),
     (3548669465166119164357886246485073748229650548659410440266699149804041100954134997902533906947023049007961407579, 3544455010925751082243728302642939034951915660678309929740340353205986763504029386919245309752019917511222036621, 3175636850764202684738330359449607637531229893074381899807850375472943768642368003936453832779883187252392044414),
     (32361271444935970345834776953097691994944457129222753186200279197437894148379391383314077848983121615282715163246467771, 13488899172484749834519510843307925481054987264255141946145178752168620462954040746177560216086561338843200799520450453, 18569788081261640790183561753492583472233333000610401269222790104975093904180448655494696716296315803763183003795759350),
     (19650249796410781127841737891757761528784810480110022497408887583016924244416300504172783932445577274531818749943947277056216631, 18858425999866030641822946754578576236972669977109203507196932745860392938116657224223232359359153801071222704084110600413686378, 1969127753979913794642839450315275120150808825434745100639280390551137800871970591312605400947287587177218531699930472717338458)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_20 : Nat.Prime 79089340706234885009770018726962095313807444217356651655130664901292101347182728592878412226714952851984158226806030605991559752884664413925781352018348000234520413046676623 :=
  DecInterval.MO239499.ladder_sound p546_15 _
    [(207197140134647187758571209225587040213196024564828582245618264432174333522513915392731731523230974088702986601121606552765490070879257770738871, 136934440656671865472987882077132987228848678701687542824782087251997715987077848267840774357216366425690105981388286914639911457728880115430079, 105005679900495313055302532701871687785044875157087469009682279294629220333868925315673224638035843855290224726098279044905128909640401953978645),
     (27969160960133841331127975831931034081050920778831297394872805233676832919597736866850506361505470328432680120058167328193551066087948881425384545823730189, 0, 5575578148926178913121303723988781516866642773830367122882143092658226370413038981877457474887417757266079279631572706498276670562096908997192390310101955),
     (151340962140318454639685490458723833826362046028731477215872379882593940866945837199467868745504022845886886419305418695642601058924431637356222739828364017512223, 9827475518379435626087129041705227612743850577608487413706772381874147680919516521129311617824764603241961874988477339176762623983709454033931092111142768832328, 151016391992546454091608404441867875369360911321883597198821517542648808660888659586036165138646821331356141370354490117943840708062069792977612227610484432594500),
     (13600918436153892521026658422521426537198184732133560043874576939173190257469084882696108491189890861035908053042257149139663926043094583723623815199958257288226673077711, 1173702097937562073162082017879669276869178224437441049324809837665538014452041173880547199805828601204952942656014030350821999542109746925100266723590455401128713233155, 4909663685945803262571846357572367363125391398864831702412538543502192394406013377078757175046054090106308198106828238111222481817185440130549446246504230784730759648998),
     (79089340706234885009770018726962095313807444217356651655130664901292101347182728592878412226714952851984158226806030605991559752884664413925781352018348000234520413046676623, 7565801267239747851634112733628074809596442168859807568009546716972165830025613692537884800449136676706112748887865910318653427256213560533025724400084873700772339857249363, 13243699152777931281751895932175173306347246348075884552761121569843916115847113202286689647455130520667452228185235566746845431346968253482638887451891520817122635847046900)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_25 : Nat.Prime 2247879911165107321197564209061454989539085193101361515549056900125036893725612561667348690697381157425128498267166255475893939233000068750436916034974846850084484478692369092481667493737950041103753977179 :=
  DecInterval.MO239499.ladder_sound p546_20 _
    [(27318723709384829040534720788592339114914112151782465188108613747544712478938469379637689814178854155422264963835724728258260257787076002812996349278114226322314748959825081312223, 4019110775246110300901801440360419089847452508762867273631430092682945117146359462157147524686534183280559477359203707951329023648754401313155112851463350049748465588944112432930, 1173030355431961174820460667121517422159688705354563137065934471532889000928137875235263528267219241591658768175485111480114356299051422412870808633708804138778415320751498069262),
     (1518374663767608798072919781429962208006926353396069415155076752088535119579400128120262799824481527993751491795496393030229926112636123215021687140760186673480224059811248518986181321, 701051514596726799317487698187058022800710254649302180852094537823105106241421571993635789912723568664585852717295207340880729945112930979359677638326258165613094334341697070387064936, 609758006608292517454114865093556622438887851224777573915468763495721733617979713210226188058854137898748993579505095821634080513504710678062522602483706851934986595737154629643433193),
     (72855106908978041583073490611888763293103560694708663101048791871035758551884360284044540579760474934432831120988048031597448324138415074213804803433829772270556136017667825717799854750910296487, 57919902218467535835795935061144899737676528625056327694528882524593591748242661571967262366830474119796540059111690209148854364356759831778818951593174078173191572248086089950058864254414849658, 14771047823990650359055022385212924291120497372539044729659396256565537102115397366419824038067987458870676655151891988033793304084676796107502953490473766069962332418922729421430964352640136271),
     (124882217286950406733198011614525277196615844061186750863836494451390938540311808981519371705410064301440695106785661328281356670606625201919194056467461853625983652128999972612644036509234192520003219883, 60715328251197530792499807478742976612905706820031284945401808596014774475130659059148130285519085612802756703125527260330362937731941923892577653957035628373360473571786491131137091952135532158157337677, 18630248977358998002038769537226559568286867684200074616352211448877335198937837603128026884992232907787549956372383496718889293158418619784206986076404037166128560269909837399262458539287325149930515101),
     (2247879911165107321197564209061454989539085193101361515549056900125036893725612561667348690697381157425128498267166255475893939233000068750436916034974846850084484478692369092481667493737950041103753977179, 485370514019726910354706934998670166882456859809087586194475325253198771169395813664357634928209988302313941686519410978501627719868958243990642170507799299987159454598138082674216067384756030290156704483, 1937067847716712390191963720314010976938520234275935086514279639882371403423239821927026120410181996558525013662142678193227326599474911339000158240588918726411261765398844232819503737133235970688244914420)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_30 : Nat.Prime 356357194962801204243832344390217833144950344200531200803912256108479419907536305000557155143864220678108731951190444481968387553634839465771070663769349782610932526592162935007008143968859386996965825549426010456199600820499 :=
  DecInterval.MO239499.ladder_sound p546_25 _
    [(7364054588976891584243220348885326545730043092600060324938710404809620863845106752022234310724620671724581097473414279633900805675592573706770190294972240643988119444361927679481636805561985619719150999845801, 7041967321589202704811123403409086209289064006854233657448653680450980920355434665400194757683099771429235577819425968476147257513571721732857686299542045281807061032352791127335764734234556255047812369692370, 2704059818886811742115840004876604015067073278455415198571774197591355395597598839948684499618912341739164604950224065880593800334260307580490443228748947005636734201234164406497554626316223953990710623042462),
     (198829473902376072774566949419903816734711163500201628773345180929859763323817882304600326389564758136564566426977213123946177897263088229725365788404419892595876341050344564548520036173501546943590419387614243, 0, 137704982726185253829227577539590374375368934063324293820779792215581775133544524727543498825518849998431835045707291169131108564341828271381210277328241571025237609974118091927953377191532249894018814265394698),
     (62233625331443710778439455168429894637964594175563109806057041631046105920354997161339902159933769296744724357990419746016598449182567145565237541427309065692429825509709929389345137281214185345641328502023171353, 323837049427682649684443560909872944136402312181384320852603083951466337000107018554064019376712006981439949815154450388302956182447952228846229711365746310259327784535798448168538107712304903841012858071586401, 22705531072989101008557563171506775558202717705278444069886425019186727026870017860707608242998754742172858462057277005780419901919350365478962525678409964824374233185167780664987527828307109678794515933956537657),
     (88291715528473832693322953199823849541405301261189841765390409760547945114690519442753177952928277574061894860583590993675389212410050744429898747189078458063913009011769711150975538900709712732822644024216198120218913, 49607526096632299222150718853124879036091909360687829655664175819457239097969483347753482156615086597441988715926708935670515939802409731859578207754456606947841163184972957343454876264229143048775192555192571039357900, 44611012963095179372998329914845502322606993308822213725993523748822958020996236973625350310260332334972647247809513853233142329276690823622090374013233261958222578762877026981780032706330275589558655834049752559359512),
     (356357194962801204243832344390217833144950344200531200803912256108479419907536305000557155143864220678108731951190444481968387553634839465771070663769349782610932526592162935007008143968859386996965825549426010456199600820499, 38310346103817737364663696438057108926159981726435943688879048372351792260542293663227620636412129826749923396695106580427315121046743199785441462191223635796420918075270312412289762283694730745432567781671114256112489662957, 8771912284295181712270630235663899391330402422222429346739115336136615523791641427777872741113639217054751824537052389290847524434196936970892393245157575974590460879275276730154379366414016705124969744471582168247654244585)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_35 : Nat.Prime 576643975177575555579975572998480221238932309138855586354980138420453279068007055108230019131585870567456083933616661491691459606512286391458588804360575093356803051415056529583760590350940373385285331529637913958023414375261019723864834448852081850193593523 :=
  DecInterval.MO239499.ladder_sound p546_30 _
    [(23875932062507680684336767074144594820711673061435590453862121159268121133804932435037329394638902785433285040729975766522034728027977701051011320287121479301191302205672783939701823334653393394329404847059827498566455775265167, 105114067865032485193738254154070897062719041686690916574522771826722610736381826493066914549031018344113584444303285142418278091158924381094072134586508896308985753729369212959223894982567729274487807410329641842093171938089, 11605201044214853123216597616273049562243248330004840540038757863904624091213562959457994198129632197010046132776658262853552873395481349924915834794923237834170342835294734803001627378050676003803853567238684071868615404846386),
     (3279085162627694110441034631808244940200873993509720267350763385282958971938054332721462557265852568123445506212215743652664054079196773135162568045143395307044948297976456880139457192851231558088913445358836126446371402250781700990728991, 484247841916327303547091084754985102025940534368123542215143674923454771539953903372141362414592181034025795284785823659541868863279050408286690100408358532653386218536805399064815717639750785815542396885225359276175280758752444039531084, 2782427179332751793416737361118287380733388515419590531675547980260990504614550364077688321635688211133110305058644779200513722541988899026091656199317890020862680218605076801865516856949176580166684983191476836624567213647246740752838609),
     (2947897561202297005286490133995612201240585720165238520348336283369380115772310845116594838982001458742977510084781953542118062114010776749540741503554173310773665286367070074821025507375743992622487500100889975395439691859916155072235070647, 1795639531666398191140936607384479887935861219505181669340011769610025499537023280393720484125544983243504123317893864842062895505399988653711564968322944765493426944234967553111523498147872116857962604693019506952187825554902860624670836586, 202190912278132671326675073753695620129949683884678420961211417809040071304098804995074693175031571681596103283286619883975538280652458898390562176929402513865313174843866504199349937511625088667917979309979161285182631798321889646580414651),
     (2259248055622512008772529033263299221745376211834597645325322489220309335067088625521442468431933043970406762886406295721005244215009467620766263643205421839583880987412695338838838629083512244222405517215294578666331562963710984684035724624210829, 1454892368073275362618290378849511841764915350591342441661625294809200478268067078860627037194874346200776043365231726763245622089996377666928344028432225267079224818616886462408328896000281880634998806630838605087360442959332981705038859069638787, 1276449550567285483868099115681857677008552909685443789454125936360475606678417343066817368854340625796815692984713278530656762809011838605041020561009289297465212855212513012180621837145432534478212449651514668228934359873060911786812087820484147),
     (576643975177575555579975572998480221238932309138855586354980138420453279068007055108230019131585870567456083933616661491691459606512286391458588804360575093356803051415056529583760590350940373385285331529637913958023414375261019723864834448852081850193593523, 0, 262905664589999879566765276328841477334244947201681075384958446623492604747001292902905344577980918369272281356413371809348997413579891535642932926239289543217157650419955384712405374987037247767675239443526575935704401495295754859453894530129514224933075598)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_40 : Nat.Prime 19271163167247225000081436989373347231430962602301995112115192820859724409621227862875523739367693311280934545715346664899269010441818927119469212553806085498324415641174678939918156414359994932796192641880976816393751590784767363481716110950880788559285157466327552916055814986026657 :=
  DecInterval.MO239499.ladder_sound p546_35 _
    [(1489471387883677660063076905055074411460162154505663979554913697540030819832662223344558139416886303675739064800531836633039040163652006570086115222528809788087523793639511685136754520385780826322499258716678280891298760414498832222581953222568010096408667725703, 800566610879679458968531942234675861271823132397408161628163861706366472519056134875590093367871017310527805812115562605144486506686448611026446436125240092452214593979072736080280762186253639612858473027746101574014002554936095217397611654194064041482233504511, 1211040621186421628690269447599219236150708029571337106291668176208118598571956117353709199868339166236862408147453006420519926885806058585833736322530985055131706861371088812794243544219304644229039135765996366485958170587409042268729754986852718294784739468665),
     (674155878307789638912156601973824884857395953529425179990103925957417554393442248599385156457290369575857141087354904804216109236853619041056166538681026022630896383640995500255007311728816775258775596467611628109775956001919672705147549436126109568740417023111266146023, 369901183301809987568907968112148382677073449631797067121364276259576428374161955427254548580741339482475318339616084642571404959073090017497553363345586899415878976591309433440003917981136363223649789900262199644300048649348844638633906264292570161904469146395302821377, 396106408189835170628081156347804186272541867037200053685750004066929131729141874558237324521936640873843881484253987491377964549051129044503355623159106129751808782872701435352474912437839548444228200737341826995870275044313837465895342785745504009395537406391032804019),
     (1384124338666036414571675428382772910395098944358399419098986771590872973469886365214071948528886972008973248991980655383126410288143282849922243157368010999412095702824043715341227789571365874433594079570719682467939002857664108686909355501713635626986445810869428896678424737983, 1132928764139215991155327955159142021334862417764094267192723842590515947712492398029894808737810964163024331397251100223853123947972235804300986228616364805406928468736963053375090427421874802595161638444830754393404982036330443918969400483626762651043666541510152252411091753831, 214890369287730079274405785375946675107707871812210091351626343353565970619501218878823658210695132208586281549161455606587475509281227665061908058830950933908858099985304659337852176648179666666800263535491270615624812178254236195265083056271387069329318703775335333786920535258),
     (377865944455827941178067391948497004537862011809843041414023388644308321757278977703441641948386143358449696974810718919593510008663116218028963195879596015724356565549677078891075796224306181735355695682108609489624620154777176160098725246177909342652959272233717402587919770799467, 0, 326323667604410087876807055377297464045934263211665848299812522329362831208021690826534419771261324226332309048579917495479182995353776048242515500137738684263328663326746893578178244236852986924574091382165338872424153573863366400437178627860490645821533867656579077172822607753304),
     (19271163167247225000081436989373347231430962602301995112115192820859724409621227862875523739367693311280934545715346664899269010441818927119469212553806085498324415641174678939918156414359994932796192641880976816393751590784767363481716110950880788559285157466327552916055814986026657, 304107554851971279289470035102414648565988022139404224359065008519603709492838210121596208437148234792704390931254678259704062348636107911878326705961858006111895296596582593549888329488043344436502525590496037122817209960050921264981608409286364864820026202753253815215370081643979, 6000108027583128640207406124466453795231494248158191519471778113844539889530275827140130002755534481146215735059990675734092638243986668228640918318718793456895466752261958829634358478704771557977350302773489484594462919288698207677584784474962166583622999026425632324029502605279709)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_45 : Nat.Prime 11178000879286888661303373734943006374251540975785696752647545532918759252214453956925402294437689559504656473091490632049178270877226258257003941759012464869076349499970388920542031862587019250594021061314272377218431842499506706837136834637048834863900442829099547954753816744347854036179282739568023517874692296739 :=
  DecInterval.MO239499.ladder_sound p546_40 _
    [(301111924488237890626272452958958550491108790660968673626799887825933193900331685357430058427620207988764602276802291639051078288153420736241705819626331154813764996335885157849114522290111168892831790180109303618766054250335964490518561913249078763203516093879808670438659784181334722301, 281529398073938096402400263050504314102687188488009483325228791983747043455158600133535155772363996270312122662840824052332118505988797273785200702787533711436992890972183605005710100470272367423176722803308492324410783371891647270562789981374200095913607002708505878416499464036814542758, 103388025310834128225193463102096385946369314145054602716480865465540437356954103740360451200710993515207561361289913414372805667472577459033987973433555093964320927390349819018609216040283778237538845450057789508269465295053430398400069369354213885310434947331583276037614823611154586494),
     (1060230141719310024789636620491141004206718607356803748273643745029502072382762880727779107226572133338839602846734708975680799206502602083343858277910848033797990572317843252248341178762845252089678897498292924421553565727520652379852138328777923273724651142817095935882277402265645352792877613, 90482713084290289984621777782957517722979308031031222666051319134356082364474121689264752820078452056921325730417878191233990389262000293495417923505762592912639305601892049267875891029373583991983439336934820452587549188157565330066080925269901779158042310903546086974513330963297666598236296, 797599176882863671278544024238575649504922804934579589949431560636576324528355237836672763864415986998473404136971325524672952914978119036685242034814616842369030260824664579670679556958218810500657445087837542213387858931297012907248944183433568665316488900127241079135675776980155701704361715),
     (5440445364647289622110763440220587236629726155284587659012537402497128749262628391770592907286763555774474503002590700754264254272524509814404990839521729141018224585078576675124977939672043913962855777859848523533197024033345434084134380057318172057161509628163546814244892249188955215839605321773496549, 4000747679466744796092438829376158176731982448492745297092520270497480265166641286390904183042829532253769259909855923656555347812582647699476165218254366679004966693785773491423637566396175238533523367500907095969730939598368786253949137629147237618643082260938344253887518945485947117148785486892449733, 3664598776338347781588751633987299578163383210078564978807328918498819554190856933120427982528488005835708345943288668517088596312994336650395471668244414365962722271919832472129186686413332960207251366698807902671387567676362424395541748723780815985420041544241439635466007110439350697712611393272386383),
     (1278504660692113061196029408451838000607985646491878099867946289586825256076717672066089333212389435607001508205608814677252099754043259806385172847287607273229259776328868201173840299224562003962053681840901603093685192279003170592994423477777454146207222321529117342021390081238182409879092709921439564117, 291745514897747194121466708002061011512017786962329927378256675802631986288182459667212215823763769064616320931424591128798851116435441046957150478378074546504469996282460427269792734384725708027456947456386010555426309062188756613452642326092283527687844516333405215908890074598684719653208708517137921937, 488131122934324844771029950112208925333316371611839574039482912559248925273832398739491561073695489936604889340991654015294613252968081548211776070759586305304118947343573889262079074964071736327720112607076821970293151279145647189356476435087691759449284873656043500663174619415680920395332563381264883961),
     (11178000879286888661303373734943006374251540975785696752647545532918759252214453956925402294437689559504656473091490632049178270877226258257003941759012464869076349499970388920542031862587019250594021061314272377218431842499506706837136834637048834863900442829099547954753816744347854036179282739568023517874692296739, 7833269783383936220444859182949407035762479239277039832352910013612335031461816478618020208010767740823623298757246475245565664262718283452341485049172571321371124909034293140945545802944733566747837706638373930144834964969970756922420259264585685456826116527053390895947871684389082731144416552044308035879029430007, 10414783394612841112147442564440746772802818639898565352699221711525283819744828716227469047993902107261998920824364972429794687577465562481388662497416900217014071075788693645184470147138413518399020378628493560516722427369044108439904906008638924851326223436000191751796068424227750443229567949500815178854075518810)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_50 : Nat.Prime 14363537852211978222479648863252834513012438919149096186774902818504846762141764346966667911006952422555123546571401973431061007547744459114823424454460178672152050096555543168904427387970093185990788073394339187789497112955339600219146099660001931618678830573220175989153557028331877681016077479804031694933400976977824507071447617355625800362638887 :=
  DecInterval.MO239499.ladder_sound p546_45 _
    [(25958690187475416102257109830415897202346043227901339961286849181031093316176892387807147512272294236043055016769274069237596644930142800658675350942564977029359594731745448661086940646218792869610831989387532029788797063077328927261505326943734585262208137555313177027605870648002812752718921623854282368695973680607196549357, 25254822826513844021261055175216366043521442139974803067851583563422747617368391555925711475984387666739062573644503048900854325429131977913271648071518422446953596672251109279755997995966974431592639202187239100401097656124612881345697291911012445110192948903085867820339625317776856837667823183699717086908429332408582814246, 5990364533826070379218410214609761441767935467233358995169687226473055600144257411330833009421403875554918888562403026221386636233832369539426205695003239561180459106669683385515144573426651647649329874518859471154470364344750062405435779782035280005293535520628910144360508240235262714102241131076262320828987234545668785985),
     (46102633772956338997608627058818633431366572772752779771245444145511221729530160880745493981795594563212465709782230746965971641395933613969807423273995399204142640582836272763590201878596718217889855893357254503028747637219847502115027280173223318506482324211457900527465862573196327975269491529918281440858308658479602565739947, 30053955445372456545252945152499225186198835675691487735546469733730617503007155940478124448076123946272970930946747589591029725423669844963151696636069979535116936232589957324980959389781367962121655190469099890601770157664749600318929760131888267393794061213890508849118694455959071942383731940128938217255834991539934524666885, 36941111285916377881988578402317417248490920460398024058563149272327895832614158194091951708837417757184737416079266537125547878054827377541769855320246657373379394114038683686090320096099687720435089580705096592357672659679718201785728219308156589775624618902351361579471130169169752497791732026873232679431499952608583588562893),
     (1093013781405635129079512679857032160059132039004217091572784768562587623816011486364473734094773004306362330838190187315832430418501253813939194178599013451080397249736136655432861111265212806963146255574181190784022842897438595961572224226809155204955271020282780617733224764520902343583981379824779749972050002675617403255451158500809, 646617272392730524631283004616803581097650858982302884203573994392426185529371395998040730128715884422036254197336726865296912074067246029826548058796552891509364189265993222586072218775957884735836682502050329264890777199684154105645455552303603371325954128810707705732979871257895089647195239451483542137367451840699742023225324770151, 846037532380729708540918759445733426779948913776806954218831588918473079886176047105229528832444499947235563060537516913392254059603274389592484601394202542597890435671886971472820270905401306137775874036287203205044309473051179211546467011423232441227417237373450668327680764090552601805050345124763543191073964452439091299876362280122),
     (1429662026078570748836002585252998065357344707017515955777202477279864611951343024164731644195963089632721928736352765009108818987399639988632465985607509594013159602654795367049352704514110545118858608285306269129911792833709020653055744177175802158034322067409610389810330643954560361066729922715020459072277376464894397712061723718547903, 162939476393359692115973501238379987638814930529807373498148042912464353370879263191800269993676332026876536970839781526652788776105256038645893881905947845650492103896532170670838266299560199589704758782780261233280317076366332403305892818309615622270178565890771533181245669329870695369731076869142789746149420293082973506249785701869646, 1411242184890774303303514682238775581312224990371519617085408519996507518016687610276813476680991774817429336932556974605189270931688648868457445027022221961305387768346755220543670400442274736980653294218793842101251537263878868929740859761455989005675695926737772991292295409285759871230575294573229982406923675969748198526865581262059589),
     (14363537852211978222479648863252834513012438919149096186774902818504846762141764346966667911006952422555123546571401973431061007547744459114823424454460178672152050096555543168904427387970093185990788073394339187789497112955339600219146099660001931618678830573220175989153557028331877681016077479804031694933400976977824507071447617355625800362638887, 0, 514603336888474770440344101506636372877247534742241718820825872674751680004079861976275450579048467552493123377449772033103747891701319010440790039800942432672170535819754914481040202709323377289667366779476864470030818342628791677333463452667697169717240416439801370873633225330640983951866889158972553696765330162400572338412245290567932621206676)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_55 : Nat.Prime 77992497931667401380894213979698659282170215701811959325853422083819583549905879874710435345353032914682921928909427886887313773942559414970117302793384217207084462473169894524001455155227627106694501347999364091518171527131204149543804340567983833328243394298800008049665337314997852046581279757338587700781701539753025021977385953986271916125547669884518387037356744647037819674806506755972453 :=
  DecInterval.MO239499.ladder_sound p546_50 _
    [(285044408677146707825108631691252500910731850350513813826547946433228683994703313465553524693932970825606426781709472162739405694784988791133670858298762245748857434166144754187743914713092009559947915962443018439893304923671003274950411002149731166636076492386639218803524766914936269559965448294407559177683858777807879940566227724799140051194628000457, 109008465631516255353818980301676408684485465436237382087437440135548009192045716662796059994692991573929308712459367776141288410254546232996918474457434988753580613023555191717903542761622857778791879559271349500802933626390787837235172872273231780527240068692611489706380260281007267491243041576954462707969241973312999662018656665849872352170400091947, 95732517376105210234895846104846824179551262530874296694163721957775660360373510364492954280780188677361526437630611648558219892537181808450280946074898159477306931572414425059818131456864754518804948642109700603808869431871949336727789742997934199835414333168564052528490957827769120786303977455316574051225682448008469298842823563522886242055565987939),
     (610530200885674758855326788073542571459386044227423045666050927911770627671206202372063104138773021616595296169438101454896316817201343712921588445657073399238752456966477764079443355421306516120237369093410437307855129204114870046822391245312024918680794522494945168986246091772739349972657432763555478086058702846482373206496696200145400257864558910256482321007, 121403838546346905966959507965469492347687058256772290933252799326649140855003348311191400607086921542350548467088490096878339371933639866179369887252200404837873674831525444614454778800563602241657865779802779340638444208240681188227066459991136497136067942274387475848970305891340546023298218870349258138636321885761348247584071765413488024539165795589655531669, 129760273477901757989204698320557899780866300138233654779189459492358686854440256380016686560988704623001384934668599221179727776822561975793565957210561977745613858521806080311990896662954130909531570555964459671075759070325764120466614146759823075235632941356145933175015901801775072188025663137906932009729162870334725868934260984341926693370891112425636818111),
     (7923818245199503956459745364732295071047762535209917687481639712608339785768351430396311130551506637934947008794218660828315213805156856319485220381065607079007334220108855166608290057253500092360868930081759096396323639499643136410035791346508865745989557382081939690917839482643011119335051377698451588558875203568982156322306543356740002264055785161359865732510416311435193, 1277659070655933569824189720729669616480287083089851474105070423914350451012736536687591361152935540042243186178738104323696123625357183662121192567637241753860726416012820329833607097391017212081573586902161282510916891898192994941219651418045414328842822461653601580553009322270835207942283439861621431778275314373292886673163592910302936010004498952380596371990385074518699, 7506924103851942672175609969395251102814327833160265951703710749798076585339881351883125932668804935341021595515670692358911719686507243919606990587274274906807148976090085774058000262877436110956911297022566672686903169310409216916230351594688834973816664317324135851399086684433077394189084312063530778170846716446264666877505687938488910795776404817651106466158537808710524),
     (41506052536109922812339678715997632329921756509118953731319249533052617086177645675784506466792716733444517454297477927464544741326351923649440340256148672730006898492201788852080015937360087822511738928644940267334606889989846608863269942769541432914072990166361161875745207053545896079459428285677533985491816956180979426346389709196597508208142372062939590910792118556909136628508693, 0, 25792627002226897401204417166909492788706850845534669540842076803194405130853966253570255321668663699314873087243577612239421505963396871689196844052112264739432424693444370251496047026025055025081662300589110187089764905471431263171501316083811047471699093738326489860738678523451339139439148331403122588285428240737960143872437863746059998571357910567886933666630609261562212632059164),
     (77992497931667401380894213979698659282170215701811959325853422083819583549905879874710435345353032914682921928909427886887313773942559414970117302793384217207084462473169894524001455155227627106694501347999364091518171527131204149543804340567983833328243394298800008049665337314997852046581279757338587700781701539753025021977385953986271916125547669884518387037356744647037819674806506755972453, 5734026513951169498276120034671910115588951717306815031423414086377440329436194510423826824659147696006057501526451022463150848114048765252794494949309588733238179747814759968103709745581946158579280617696710145450679236004842710165958116717176475708380757957702076696027523834758452460667896859916833810580407189980800605852175477450415471648659037359970929634911805934525864028765943344010310, 17720046947326577641130087695182051183923681750193921049764393307108730563473045149307194226773259250986734988643913495505731491875081905702165597040475532854163261237567218628696046249777437526131079060714368483475159422161058782625931917837789631101361996369246409719135517572384296352179838153209803960261234369526435905344405483132957137465554751134579912592286689575812466579134504701928366)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_60 : Nat.Prime 18820070777623732756733699693123727395483391629510707493426081277369023641580093213075731758635712345805422179324992008362105282558009977629171472092191440158576316175461485069901845722422598386440906817918548519426458491925100843865648177640187730022918551082243153496159160242193869595334712290586918949297331592530595499656605481097660357285479775224347969721547203911243478982602059618179727687772016784658064063 :=
  DecInterval.MO239499.ladder_sound p546_55 _
    [(417103878938557262585022256363428429841046313573290358474664101304267132824896645569951408226948020027724266475807620339073354063044807751260187335339018793623487705306512595914359782170157349766602207984419526527362532216985745209696489879448495680778539670660705323920058263624857214643635510309266039956338262403366544162226140062437289541953591852335841269711786899402053740515223523902995237737, 307245367268600511939174087212905883019541781518976382126534020418825394908599451467765790710249312112695972539247773326141183636057896024436169449709962879049186405811215643868206374248788661930364178138794267375699477406644819531741608526428602434923576262108265721136778818969873654322770242402171948748323866327293580129074924180714994985172290993584273952622988265242672605745976364008158924159, 6484049843596783080117449274008765084674267165245043805739839808697086969872034462710498215477500876197700908452148072909594748653520597803493531742738170828079284864364608219182822761665025420757538446579427783101942381038474140428966709065808541391211591582804885358904376211556387694181587231063902016152181170977787232590933403694969284085996530597973672291522000862721949756643120513035173729),
     (19625376924305532012908840001018312759804175377622019220352487626433068040926007740623872492586716253619129238987255950035381108118036852387074495994885908955795721341323652521580164464651970157735826086705152670652354447275194495082920714818541338870015167555839027708954152657293928017915494471183999343244837063656634324388246870188019619204810068985501632517000144384364041428401790430175311289858681671, 0, 14654551685579191797561863448346647364951662787032941624219323122321364717325267273221416084682026272507484258690439511024952384461278694146716892318478783580091436129587786258745901480503400808442222934476444617062223838632346800922425505798497727779784224708351355325725676311620681657694120132986901514152226632557706560416284454366966478898304908129966356646016558214194766652039595476798966655078508001),
     (1570030153944442561032707200081465020784334030209761537628199010114645443274080619249909799406937300289530339118980476002830488649442948190965959679590872716463657707305892201726413157172157612618866086935510176234045640253892580823166974063370152263360620592949801641558649880724820635709419532575310638297711454187831057560805326843150853199100912735230925808628081354473557597704763045396350653378025514577, 1242228918688594502135098027585085994760847234380081467210973689521785028857689531250802982179581711064690993612911373667674558060397264929866661143735350426713458176618501177956792504295700985008508826133460631803074924109735867510651064190197733864473624696062940041225809331700676562393233669297371549785528706876986956672104818231089681235040947536262389814064936212441232881099463607740484138867764231499, 730831136986496464748860660530515583582579591095241743386600923095968806776242366774443931271599829899650599313240246125526210341408500370622912747456023487812884350734453470950452987958670821307168629716951993822065543174495675315805088720782261997155333917444890363535758554518345569275050450654287132771747220291266208146971697053355116880542403493106665166555089780640114459705583346016613537686088660463),
     (3136678462937288792788949948853954565913898604918451248904346879561503940263348868845955293105952057634237029887498668060350880426334996271528578682031906693096052695910247511650307620403766397740151136319758708353694335494172670491866655383975487641724010642525298246117021016330212076203573525259340623848732497303519997972126547864567048940192952528095458351374687847952900218411519283653987207221477459774888567, 2377982866429254268436202244933973220525923974224109028227503726293350477638095483487631486036956712110735424979976950284018084406166884147045245823123792606611589559233373493288399821424087933520640476738368530724642985857312826219930323803003440310991258845896249164272816752408109215186302885952577967970947755514644346563964168094394613043234931160633754455711682720098226382730699319042967590218519224295033191, 161564680285267680688312099117853080594766877900235747978331162894410149104826259474156149094352192059245520052505934320590056007754895668192162998505041663196531131705464368401440052546013670917878497628615558384824904962561894770091579729176094294351282937275507352968479261643832437876412462982037612975350183236771748170683704917744868583049012394066396392308035759305195650644698115878083713401760729085118275),
     (18820070777623732756733699693123727395483391629510707493426081277369023641580093213075731758635712345805422179324992008362105282558009977629171472092191440158576316175461485069901845722422598386440906817918548519426458491925100843865648177640187730022918551082243153496159160242193869595334712290586918949297331592530595499656605481097660357285479775224347969721547203911243478982602059618179727687772016784658064063, 10455686039953338880341155990901301646957565512747930567635644622055421201077496308598691770248483970192319246072831185736441756788467214046763660714918057276582287382708275363012235028764190730114558291528577827264385941527266605559488896480007634156451460578293519215079153407631662352635366142490182701368302399499373624379198816431612428140604716240731204505517629623759236446994831747511316519382659790200129534, 4798573747289853392243573037083421960303018899481776748493776994300166965538130959806177144121731293724519281256084169144157776464757248052789283220245248537408407820036537185928292843976463610911451530229847724346723548043189916276731322370866954221344995089503741551197115416241490313616806352331032723952423807002771967562733366531753281995594466927987531363141182076530126162069816639195565167562810581150818505)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_65 : Nat.Prime 88225272545710728365616635060018972021009823348799152466308114566595805722749143260125578830007395044192899958423335621805643773107541561139507023903200470103088715457633908259885529617725486109575003981340128762034447227842234476606490327226971479715162016685925109168575367820439080310182435276012862994400113786098394852897920400581250551099018575951255135035040128422211406933991599159979818554136213985890598894864652801332148117372908458300305552399588824953 :=
  DecInterval.MO239499.ladder_sound p546_60 _
    [(24032500674083265195801487135860708151349435523364056248637183271202826424829859894955138482170258030455618602334278464841637591168923999319569773130650800415726205548401278323875220891277564545670662619306918225423080142244620683572198806132644112156580118502757470563770212786029253758385597724641352180400192041963418832157122442358827605112468364604244451083584844076349135679298461622957986416594748159715106944120733821885443, 12638702570872831867760856747628016949750735870179069643331103496517067863511261829946038512948195506094157146523285433706501204713396756770445451971512663936794057116422987667135112219743958500575132930227457602830893281714604965095646603072573378925563360210819778580155321397633084017772359467059896913396977472692123240390095842262528170090305549909656093034698170265516087178237532428522548990058238294165047362801519401253975, 23715960708356515539051654864161278333558871559523290386311434076958670995618537440763267313669071728820347369887623994843305799038599353337026010052578026204772245822727481610202425204794586800297683919570447222267865612845973300038873889095737982767795665402970280464397291448034952470302342440387919017208136665583608346547615588913338183474774041434107276171101406702023875767602214726082855775563702969188457448530566394853727),
     (1339874154878507657636442025972072124132970076356079768261072301280747744027492085116175054799967082399772249471904920237698030737006246349461152750928617040858146129702581400203858487716745367451058283152925705660511835208971304166572931745875333281948362918664353981999258392091365545501151272159957077710051037217881742020749280012129928757085886261683878298039121775280804576915681351558450256614341106192919914438453676472130412505992827849, 1005243074197579714599481140098166864675551980271179861912607872298087893975752822061777252511636827199342350832633150024512237281831273102063968476870111465633364643813366127276972794559554570000903388776881662914485412726471612488184049197110317929117521918332178492407586147188394535608012088504229956226779032017368060466666604485127463617980551160659771070009156325241099834154443289825027622430163570741971822799960527340804326575080841189, 1000810100064006817443674318489803227777045252873482440740036510751357173756139169510581122138076311411707790714655926042719944682579617441944825819179302117033475535720374127469021559014975570661758470606548120476132606719559746719364010627788405082709029227190923485610234139785615763910733216400870750571164170931472638230142473864124653974024961362592971914470898730674669821415979759100471814759789920206734136311089958297199726624943231565),
     (37338273073999372895354729937763733883213477117814874902131301819790597382814121935932450252110682685234453276033574412263931022548153067020433943710127771077593958196421835879480924477202543154758641176622580639641483311768634141668869984101897953697769931520989935242473492757539853440561586547992817627453002069948399680114455773708498745018576795843799712557887152236470425643566194106279473407022036042064248811054024024028162609755511539590967, 35684012031599678884129515334090177848177970757032121955538595167126654201184114325105695488720174693036032075581343203075791603970693797563094307762678867782865607254111407393115694076029794840754654787093846860206469703849150373454009230611232143525645904346022824228685444484093827869188098287397781201562365051268950122287528254220069772394194402376872170895654440415266651398594066113159219983745001121471697920075102300819553989694667486487059, 30435232090779758240188866680326830232612277792305811664966405218532922248683922500605829070894990728239383628200104863310028531553748884245500914516839249141947154264811732562381870746219149294652592887052166164760395820487107669226448536259444613649967756075199155868033538785612259794859147495490410151112307609118549526280784088293589919876574596674858266446123427848875147998940670033444539741308614767734216634991744819108473562093227186948668),
     (976555312649382652535162247924085829953447631391629166021440545377596447202011287739421941587721116944629589518219910277016575489031505864333591901393427169389354410631887925909467438107288635558752440925145838768536697377974347247935085899799243612268521098312985063614119042564151339470843100194945551037828803388536674823214349991287159816331775698594110261641679309099382011381813514593518088472984557556112175366818953522282014882329633502745996913803, 909172211122716331623453602151443942697126160674396096202033398274450118379699133873349146829464438845317562162291574619836613868011625119130512204485051874828273230346319136873246962957236530363086911013914400532995873660960734371537930255526043281849527281703668788488845983622292971203083130062511354323481336552476691724311375990023407348267399408519545216797690989225217447517659071133615924412876229940532485267689437123884246426363328249458219531884, 924098419180288969599428972685877069997600130515222110684999813894729464169471078076477457300256391860428894016651693163576881855628102268587564439533982884680125235612967877267628665553961208252242710889293924425688106495806399082480691556511907107954921839427724371955460458996368469810387147970326963843428925907312355493191345411309506339569696249716100982439502991350534575674709966977025656499454158773197246759914818055889184895398626847500987869995),
     (88225272545710728365616635060018972021009823348799152466308114566595805722749143260125578830007395044192899958423335621805643773107541561139507023903200470103088715457633908259885529617725486109575003981340128762034447227842234476606490327226971479715162016685925109168575367820439080310182435276012862994400113786098394852897920400581250551099018575951255135035040128422211406933991599159979818554136213985890598894864652801332148117372908458300305552399588824953, 0, 44660169678622541464972940580200970174985471487873731413095731251641006359503764438543408102103004319358415580052269106015445895377073385133671323735835252003028583247614977326995446288401833901250531817653829227942158855505251626234211588239324812278202409174526225041376148065588902867405693637080825049011609224324719597219945474669861878205154245205916813282390655740394736592878816055361603857095595847145039252378804435485952157195073569502397157497337358535)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_70 : Nat.Prime 1431081333974756517028132831382474873876336167114511423909243783132265984586534391890171026552842408104929742283921944684292216056235470185926103641394444883353415641962023052665982504231334824629624319166764366169350924121698307726027900069205845851198356656449611958753684074688187442724008212905171163021738872324776016835750294457474416463248777292273254135536949754272962475367150171552125264035772259103008893490686928647499895150227808598956722477361282348855660770945944817101689103937499695033 :=
  DecInterval.MO239499.ladder_sound p546_65 _
    [(136076895869053313216559785583872062065765131336720836780984309745226038830653823581552490275826805968262245037872984396360588842765609953070352843527818341077601972947545387421882243171787435265686294640739387799986690715279305612028302943088204274556752965440200175614202150760678205592276451529533245181131979829858229133837617488460539311941044191404992606986016169816055754436211149219081802957090574039848194517208613047046690034687166694868208972975139325171052763, 92698298282606665417636316475560741806926304827708429498487189508373651385927327283373391505371007018090852338566628614932150592690683438553242691723731202440908749897636263921374572429262263879155704523148710371860862963720702129567131001884354796148893403923987480379226170141371778504889617701361072307965193061720241666889326400956675814681629005922610750338822612264094122221395880844726897038455230795969748739737676222051601671909120862710398463110259243942860548, 89174625062517777018247714297504728074506808766252799136111646605837247097367576560208063435254584984838808455076803891797003176121780689630294179439491431270045963613757132143097215045850801389758781377237945334376627382029704985683151015305911344099333323168032449213221414882759529098833240874081863751038224610091531799274081487041898533221969753378000191402060205690758717472728759519066834402367230397526190736540746329582038946403205826348617453747929431340227572),
     (3079559618591175774962410286670709889440804062767334410202570923572538831159667525923667764507691823679384671213742707873474971082930114868857376700593507876076084740987424083677218462666694181833097214337623345071515629446098085045242957794640403826116098005850134068292547242904530100615756220330242856242832481077317826142895492710845349580862084234085509675968304998161211520252481697961308050073906682056171821510792850284618129826798639967475738721255718772599091368854962649, 0, 690878773300929511343373199366353627921043398909657878124053567052228565065520570687263913444472540672060649097553276400325631394537339705558978858753906232057021422564415108931121476341467826931179186400409417577910064212099227589845683700954122018173860715575102624106578488712888694087762194461249197858162178436746555513981978801534827409502505802613496790288217927406034599819820307596444351951189597541356174760531811911064578447578579507450533374608940464771390755609505224),
     (47066529499288318327208146638999248033725654354210187409025657977264910112038388783810050294215185187191291286496688233094659430895210566781168307095315093055213619117084561655906943981846449862094868935856639172607480982045805681339181921771284974331665392531143654360635129037681015358034441499166023465213812344219870557756053330218410358824592472043340179071237786747409820021930735355532441939915958334884951755798095700088802788620566858633059477424139638285074644513596356029302277, 32107547654637470123268370577777194063152247021194649512508787253515743666228849032300879368889488316911894013569982622371121380827100130488010801260866812232391395304975365692994048554319881805488384644086133045039278407954392859487634188870287480945673596002831050098215398591865651018174021274249945517510116321308823430396194623221099964896008798643731862380574995294974061798155352911305161961389289165627808904514648892973567366328675154476615204231524279622487765069378494994128634, 35153565492630187588354033847492847929532315645613969582090897721161155705867425506875404951638953007307572357974840850507242790269831550325238667103057696483708004235043182989321086726919561527330134452914371158904140481914490400396493763318459465833524238963126071104341215187883954714088133510899432640766071468338857583721813460049015062072536384369725560780582900813652135415137867247558389760655070143190309488055615253277149455512895166251100653255595343849006730781209228019061066),
     (190760644060615554180174618327863952280690077097613889568780991781854680684091589740782133842454145563686303584171077408732654673418288427164075148657312072152780798281543728391390843958423661291070503797026958566578120420231650426467704328939018163584061430381707107595556313730764122261878431833142241852698730077322405813859892859951995003662864111602606011730152880522538325377549410323856475882998446798078237175654381609002135868184149723650780954391488491758940613210542575734807196633, 0, 189136483442908355018230184967926492027295992709465314365237407639767739567341531072145329245898236365516532016340682511779950709177206131879723782240077387174695615643685549602797377090896968714995870094162983567457732602240886903883076381366201756593877877616957800827771513321791696816545232099357920277434227836944917263055984579075078790365300419057073032249749269013083424196644990235408040299066333444469309287546744679917534850577047804583578639235610060523645098303329101889832413991),
     (1431081333974756517028132831382474873876336167114511423909243783132265984586534391890171026552842408104929742283921944684292216056235470185926103641394444883353415641962023052665982504231334824629624319166764366169350924121698307726027900069205845851198356656449611958753684074688187442724008212905171163021738872324776016835750294457474416463248777292273254135536949754272962475367150171552125264035772259103008893490686928647499895150227808598956722477361282348855660770945944817101689103937499695033, 989059235438528074751842530906264595684360699286558199246098493152334093807150979510788554606792644875293163066546650850587898899240233528566618649273585851282289474322662253600017427916954912546109473613927665899991790033273655099687743330282923184810887091161648717378452155873625942249849867849567099611890236850341418090274192248347106401326588948892064555593549711395820427956357050257826690342445168070139698953536699784351784101793074716567444412189784697279939668293938763240412472815019035867, 776514187330975028389545039620895656877277317636503831165464144585193523084686558402362244328713035197544316764336472591764847387937513903423761686850890919779272375479109233663997043890828637642801868293147051519810282636513106869058829453064429066262813362934754836564662924764756355037501286193755631149947574028733340176989968157664036422047777969808549900285601601008368091937392451066327823692249701462268536683018996892754225794635858114963246945144408097968363151008360483638120459647212946853)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_75 : Nat.Prime 1454816403784688580502144953664228472934009332978928418840152917614366805461097963498825187745002539076521361379132664588566180641311526997148754793980117530485583178241903199664714864611919475481424861966801386448179778669411474594952853750254385559324781183465153811234296526893851829477634634060850045967122945384509422920048594394155464475942262255695564365864759077719503628957464502468612003983823976361156205509301690764403207021223594162359736498533367113367592566823302596889743844466695210162477676878957288570586240543208055903 :=
  DecInterval.MO239499.ladder_sound p546_70 _
    [(3657185931392125421543369111578650876832477237199490130396236324036607616597310446859658543167384180632122874464602807807997019997607198806748028964215722687688425164419135537009488410701198900560343569824396650843577842766133910168672270811470623708356911315956110473244587577491793481287301329041233810290025580787949730127865204112224103912180437810831025285747820468090195550456231799049231524291599517056505215792931263101771508486008971505432262013426333241911838005049858148599384015989048157495138188447, 890362406177334663691354710695638759072155539414243362883225183083953168195160282885352504256722893537426432612015608116228995208409708940160812142391342915771455711320126797939306677439429920547091564968365256475720037185204124745571998704053310185987840718014896682705451372281447643287672452963380034276937863156876935180129456905033305260480687156440202421324154741084344491829747261885319678371681784754642128389741776004533712699326451760696623170795984974683258569952324152577423104566707483127728210528, 3309277446244488120075945063591172550239087134855254286328647431831453170643045180402090377706210497725367552974862123281959758192835735055460767392437716546533995707672439426949875079065296569900659416058822945017458355765731505580463536370466419700588127308484703457085470825860993862071961180754586466844570830970108383649975415484949218609812778581336371789313292240035641833375014594266565879839957363789696086282484369775578481537804704237207853989168642502552280046482626133677442650295896889703886285517),
     (32589611725389202510047282727463412665606794060521408892306118243140122754589775277288699858214111017561980892730387978905574980850017468609192075619515118109546016185883153809149381337902435443164587110902868010075270855496622911180528339856699669928142314488142927647634849718678935216640067607881997324170735256427002636731027514877554269008290405061502432246274510853590505321407248774545308740346376711300590344715472586239612102948914241330819128824484749424408733529499678781830283243102124461159485195183406811, 11534881837693667477745014127252825917306472000126227219575268106626799616480467882512003197850617137377008237680674976659055967009049742982419192030521369955976212736722441221847772000860460446651627847837564426122748163933323762690452043747827844976048010737001755241176370740705825234899565121460160282609100361630626094769557162257211214993026252236480081957230707803278308160411520846336811552548715305308580100868671467198505981699695361537614172413205347717509120148783384224199522500838928536426806348766070852, 2722406495377196344910946445434114674048849086916887841799136344624825311053515134659182626091572860194824621158665501073545189436889391797636750812896222718773539115742515356819427145824047494577793495457158614921077599743870702626135150863129028005557618521738231195420167859111172524137383109557940247502702546933004561675244427238919691611133594992975904969458714685128878080829242922444048902980219219754536785439089772389731830889485006425343733517136782839828193412376104376736481352692575368594060204614826156),
     (17787203908806329469955919258255899383832300261280276160223596345433078141688739808404400502488988870193723322296449639165990797723766407460935774319314777464947366929812386968713102050106427063473643568196131158635956657975774886313231693474502396224362301249251544824577144416047754235890045898926182851330794435962380656659860683947646860275521542086823543096514273940174837880365062139770688420275680031695830391233295634555983183339036703250606609499465175212572909140810765962005836166721897171454764076454629383371823312207, 3550172525625223699159221381878203581637943512931433426206514462296064426995361384752316460747997415181485788578474605609488852599139540773750997616550329005923278476651419357166914651345040904641915813079522063858702392949780961445166384218318745720168473006943953116187469079838168219772495459671798588020606536586488051072546849283560172016966864270326207713054693038837012562728050467041026237693960500094067471958059427684794738199707082114309925098580926887385385328790204646282416611066075011330024912061161620511083640460, 8718705262594248965252820194241201327894121909268074221099421728863548201364387376257678012356614666475260153064151836631293439972444895813227794122118463381413762010260782337204826165801729729892403194125032582762626518328272938745129078177351005096194220191378752712326882801865815393320704364159144270284879081441693876857976901053701501268623024958224115612167953808253305304393652114597912798995921100068902371170682345623290176963363320038297541969363824249099883085084602298432811460399516863092692749807992906166496587333),
     (2408636430107100298844610850437464359162267107581007315960518075520474843478639012415273489644043938868412849965451431438023477882966104299915156943675691275638382745433614568981316001013111714373219970143710904715529434883131580455219956540156267482325796661366148693976720910581403429109696390239585683814169821748196366122228934253706026089411647659520735039938186209771163492509506764062962772712690576992271213056161869073385593561203965316562292868746256410112373035828960174873934149433132681954061821265896166372586657737593653, 1895423454255133151995592848856932400700701476965156407172079350435076897087519361144053797234193417842163492335148756065461351554850962416047791478905228554550449996605467632933871637206472894626058699438951301249834951453541792020288542008511927637464140482831434157448198083506325582560891740764692496393808576660236528398417118897209854115478998539752650176174830729781639951387009935420310333729973070184686335765529438627579593921597636514176275542632268022224234552436420562479493948746178718839210835137542943746474530939716975, 2166422624085347565034326302281564621852787288972798780670426773709579445063488921787566211377772265041118011774354734734787718427158333478148059842925812366093172648411913101615989077471317405966722019353532404253558763976840877461488653343343744125428278234239100952028105096751191803859362135213276487521875204134276267583137773906817250508068782266069033795666320255289727706193533919114429981945647967011712240604583357549282765592619724668035416192160942361920487505393374552753138381721326765680645065368259202163765817080471963),
     (1454816403784688580502144953664228472934009332978928418840152917614366805461097963498825187745002539076521361379132664588566180641311526997148754793980117530485583178241903199664714864611919475481424861966801386448179778669411474594952853750254385559324781183465153811234296526893851829477634634060850045967122945384509422920048594394155464475942262255695564365864759077719503628957464502468612003983823976361156205509301690764403207021223594162359736498533367113367592566823302596889743844466695210162477676878957288570586240543208055903, 1182126904790425580676614450731984449983522715494029161091020696098344431675822579711131026161701818921332803072563226054509872601379443667122892336011523603133213077537816650758695591848101562597729618900054877147640454167332141933703261056829354192073668945489460039015294878638206601526701277865025821372476797853932094441256524471745713458674613006161110270359650355176682616289326859967470657487933894672554612002267252394929992251179585558042222373959988159164945963781292613723326658030026938851915404149118583881279957914348798241, 812351198556056423886496148677861638223670393561093906914744227964965464568047494586397182193215717401868899522625210440958128734051334427161903272458930960066499042489812011681320034484413669403215583473266025928982964604924188685863609085239020448940651062966993385958055276083237926746498534768997759445098277716138045753297916411155444669875241035957748227366505545909163199079884613061321496346731499671643550186364570036673492799274222540814868410263657585530951752188890311313233837487896765597809911213359897688441572060416956327)]
    (by decide +kernel)

set_option maxRecDepth 28000 in
set_option maxHeartbeats 0 in
theorem p546_77 : Nat.Prime 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666633 :=
  DecInterval.MO239499.ladder_sound p546_75 _
    [(7279901284538581656832733348135799278561782702226557807876125199742291494527334209348121239475992705538912892341179853601185167929122881093732368989076508122549858223922483611122233182518045055309050009281874137786691612461735018873144080166272945338861205042059629671421662469035275817695178543526391868447750093040677964844999221640589369530930147420620811872301636890682705288234726182286116158215215402442687216372381503820522457460945360747686633321701637915756671967689137960037385445080875607364148272347095110168385259377424955209511, 4050332122682153862523989123038697515484832730135952538167093351625524396261458219247816143459863677255389992565797723448953019916710880890365288886487169325069366025243301264465171265396579809766855194259547114892450105038467252306883272607050506514050134877392668150460273099840947520772268128706744627741171771652743758370954545518156448583097516507982546091291570950301133596538977574063291834159780032781564911670390576687924169710334593402073068922199032563945747745999115594945548818198348440774509767421783105495331403306184207604001, 1202039861199740279625773273251354632078337042279758835678504323347107035550468903263883218928137192232468763925097273649117894213891114883083268142337263209253241811379786342527681293156325623865370461247544664708221908162971573196239491760246759644548759024019601766187401367390394754992408557685363017218757249070171495027658800722460945953436661665630158470580937428990614463470010183979143475260284700321373707797259268788450779101191257092525799287571980228064308414486512852973929600169896685699124277246549589846224442283165668546593),
     (1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999996666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666633, 0, 1956042818906013129278836578539620734899844415967931907729448901715605521991969476271482999095626357896321634961874394015822559622721315834545875881591950056632731042949664311680158915100721000912131567634156088095472064892714552234387791397716569760226648238097498400723592898475283123180967184542434466094398502055664733433017515856753128083333362836962969085735778990795114077649468588802560955610869833321922140627145386892500853461447252466821056970409798943418535726132248552796732951201501193763756471186375576590157031363395126104682092137)]
    (by decide +kernel)

end DecInterval.DigitCertificates

open DecInterval.TwoPositions

theorem OMA.solution : OMA.R_oeis_a213653_R1_H2_R1_H2_R1.H1 := by
  intro k c lo hi _ hc hp
  rcases classify k c lo hi hc hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, 244, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DecInterval.DigitCertificates.p386_57 (by decide +kernel)⟩
  · exact ⟨1, 193, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DecInterval.DigitCertificates.p401_61 (by decide +kernel)⟩
  · exact ⟨2, 130, by decide, by decide, by decide, by decide,
      twoFactors Nat.prime_three DecInterval.DigitCertificates.p546_77 (by decide +kernel)⟩
