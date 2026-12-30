import OMAReductions.R_e_local_subquadratic_colouring_R1
import Mathlib

-- Credit: @Qwert-ly

namespace OMA.LocalSelectorH2

abbrev Packet := ℕ × ℕ × ℕ × List ℕ

def modulus (m : ℕ) : ℕ := Nat.findGreatest Nat.Prime (8 * m)

lemma modulus_spec {m : ℕ} (hm : 0 < m) :
    (modulus m).Prime ∧ 4 * m < modulus m ∧ modulus m ≤ 8 * m := by
  obtain ⟨s, hs, hlo, hhi⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (4 * m) (by omega)
  have h : s ≤ 8 * m := by omega
  exact ⟨Nat.findGreatest_spec h hs, hlo.trans_le (Nat.le_findGreatest h hs),
    Nat.findGreatest_le (P := Nat.Prime) _⟩

-- Horner evaluation. Reduction modulo q at the end also reduces each digit.
def horner (q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, p, _ => p
  | d + 1, p, x => p + x * horner q d (p / q) x

def ordinate (q p x : ℕ) : ℕ := horner q 4 p x % q

def slot (m b p x : ℕ) : ℕ :=
  b * (100 * m^2) + (ordinate (modulus m) p x + modulus m * x)

-- Only the selected label is required to be in range in the statement.
def slots (m b p : ℕ) : Finset ℕ :=
  if p < m^5 then (Finset.range (modulus m)).image (slot m b p) else ∅

def clearAt (a : Packet) (x : ℕ) : Prop :=
  ∀ r ∈ a.2.2.2, a.1^5 ≤ r ∨
    ordinate (modulus a.1) a.2.2.1 x ≠ ordinate (modulus a.1) r x

instance clearAtDec (a : Packet) (x : ℕ) : Decidable (clearAt a x) := by
  unfold clearAt
  infer_instance

def pick (a : Packet) : ℕ :=
  Nat.findGreatest (clearAt a) (modulus a.1 - 1)

def selectSlot (a : Packet) : ℕ :=
  slot a.1 a.2.1 a.2.2.1 (pick a)

def answer (n : ℕ) : ℕ :=
  Nat.casesOn (motive := fun _ => ℕ) n 0 (fun k => ((Encodable.decode (α := Packet) k).map selectSlot).getD 0)

lemma answer_code (a : Packet) :
    answer (Encodable.encode a + 1) = selectSlot a := by
  change ((Encodable.decode (α := Packet) (Encodable.encode a)).map selectSlot).getD 0 = _
  rw [Encodable.encodek]
  rfl

section Recursion

open Primrec

lemma prime_prim : PrimrecPred Nat.Prime := by
  have hd : PrimrecRel fun d n : ℕ => ¬ n % d = 0 ∨ d = 1 :=
    PrimrecPred.or (PrimrecPred.not (Primrec.eq.comp (nat_mod.comp snd fst) (const 0)))
      (Primrec.eq.comp fst (const 1))
  refine ((nat_le.comp (const 2) Primrec.id).and
    (hd.forall_lt.comp Primrec.id Primrec.id)).of_eq ?_
  intro n
  simp only [id_eq, Nat.prime_def_lt, Nat.dvd_iff_mod_eq_zero, ← imp_iff_not_or]

lemma modulus_prim : Primrec modulus := by
  have h : PrimrecRel fun (_ : ℕ) (r : ℕ) => Nat.Prime r :=
    prime_prim.comp snd
  exact nat_findGreatest (nat_mul.comp (const 8) Primrec.id) h

lemma pow_prim : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

variable {α : Type} [Primcodable α] {q p x : α → ℕ}

lemma horner_prim (d : ℕ) (hq : Primrec q) (hp : Primrec p) (hx : Primrec x) :
    Primrec fun a => horner (q a) d (p a) (x a) := by
  induction d generalizing p with
  | zero => exact hp
  | succ d ih =>
    exact nat_add.comp hp (nat_mul.comp hx (ih (p := fun a => p a / q a) (nat_div.comp hp hq)))

lemma ordinate_prim (hq : Primrec q) (hp : Primrec p) (hx : Primrec x) :
    Primrec fun a => ordinate (q a) (p a) (x a) :=
  nat_mod.comp (horner_prim 4 hq hp hx) hq

lemma clearAt_prim : PrimrecRel clearAt := by
  have hm : Primrec (fun z : ℕ × (Packet × ℕ) => z.2.1.1) :=
    fst.comp (fst.comp snd)
  have hp : Primrec (fun z : ℕ × (Packet × ℕ) => z.2.1.2.2.1) :=
    fst.comp (snd.comp (snd.comp (fst.comp snd)))
  have hx : Primrec (fun z : ℕ × (Packet × ℕ) => z.2.2) := snd.comp snd
  have hr : Primrec (fun z : ℕ × (Packet × ℕ) => z.1) := fst
  have hq := modulus_prim.comp hm
  have test : PrimrecRel fun (r : ℕ) (z : Packet × ℕ) =>
      z.1.1^5 ≤ r ∨ ordinate (modulus z.1.1) z.1.2.2.1 z.2 ≠
        ordinate (modulus z.1.1) r z.2 :=
    PrimrecPred.or (nat_le.comp (pow_prim.comp hm (const 5)) hr)
      (PrimrecPred.not (Primrec.eq.comp (ordinate_prim hq hp hx) (ordinate_prim hq hr hx)))
  have ht : Primrec (fun z : Packet × ℕ => z.1.2.2.2) :=
    snd.comp (snd.comp (snd.comp fst))
  exact test.forall_mem_list.comp ht Primrec.id

lemma pick_prim : Primrec pick :=
  nat_findGreatest (nat_sub.comp (modulus_prim.comp fst) (const 1)) clearAt_prim

lemma selectSlot_prim : Primrec selectSlot := by
  have hm : Primrec (fun a : Packet => a.1) := fst
  have hb : Primrec (fun a : Packet => a.2.1) := fst.comp snd
  have hp : Primrec (fun a : Packet => a.2.2.1) := fst.comp (snd.comp snd)
  have hq := modulus_prim.comp hm
  exact nat_add.comp
    (nat_mul.comp hb (nat_mul.comp (const 100) (pow_prim.comp hm (const 2))))
    (nat_add.comp (ordinate_prim hq hp pick_prim) (nat_mul.comp hq pick_prim))

lemma answer_prim : Primrec answer := by
  have hd : Primrec (Encodable.decode (α := Packet)) := Primrec.decode
  exact nat_casesOn₁ 0 (option_getD.comp ((option_map₁ selectSlot_prim).comp hd) (const 0))

end Recursion

section Polynomials

open Classical Polynomial

noncomputable def digitsPoly (q : ℕ) : ℕ → ℕ → Polynomial (ZMod q)
  | 0, p => C (p : ZMod q)
  | d + 1, p => C (p : ZMod q) + X * digitsPoly q d (p / q)

lemma digits_degree (q d p : ℕ) : (digitsPoly q d p).natDegree ≤ d := by
  induction d generalizing p with
  | zero => simp [digitsPoly]
  | succ d ih =>
    rw [digitsPoly, natDegree_C_add]
    exact (natDegree_mul_le_of_le natDegree_X_le (ih (p / q))).trans
      (by omega : 1 + d ≤ d + 1)

lemma digits_eval (q d p x : ℕ) :
    (digitsPoly q d p).eval (x : ZMod q) = (horner q d p x : ZMod q) := by
  induction d generalizing p with
  | zero => simp only [digitsPoly, horner, eval_C]
  | succ d ih =>
    simp only [digitsPoly, horner, eval_add, eval_C, eval_mul, eval_X, ih,
      Nat.cast_add, Nat.cast_mul]

-- Equality recovers the low digit by evaluation at zero and the remaining
-- digits by cancellation of X.
lemma digits_injective {q : ℕ} [Fact q.Prime] (d : ℕ) {p r : ℕ}
    (hp : p < q^(d+1)) (hr : r < q^(d+1))
    (he : digitsPoly q d p = digitsPoly q d r) : p = r := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  induction d generalizing p r with
  | zero =>
    rw [pow_one] at hp hr
    simp only [digitsPoly, C_inj] at he
    simpa only [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hr] using
      (ZMod.natCast_eq_natCast_iff' p r q).mp he
  | succ d ih =>
    simp only [digitsPoly] at he
    have low : (p : ZMod q) = (r : ZMod q) := by
      simpa only [eval_add, eval_C, eval_mul, eval_X, zero_mul, add_zero] using
        congrArg (fun f : Polynomial (ZMod q) => f.eval 0) he
    have hm := (ZMod.natCast_eq_natCast_iff' p r q).mp low
    rw [low] at he
    have tail : digitsPoly q d (p / q) = digitsPoly q d (r / q) :=
      mul_left_cancel₀ X_ne_zero (add_left_cancel he)
    have small (a : ℕ) (ha : a < q^(d+1+1)) : a / q < q^(d+1) := by
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      rwa [← pow_succ]
    have hd := ih (small p hp) (small r hr) tail
    calc
      p = p % q + q * (p / q) := (Nat.mod_add_div p q).symm
      _ = r % q + q * (r / q) := by rw [hm, hd]
      _ = r := Nat.mod_add_div r q

lemma collision_root {q : ℕ} [Fact q.Prime] {p r : ℕ}
    (hp : p < q^5) (hr : r < q^5) (hne : p ≠ r) (z : ZMod q)
    (he : ordinate q p z.val = ordinate q r z.val) :
    z ∈ (digitsPoly q 4 p - digitsPoly q 4 r).roots.toFinset := by
  have hn : digitsPoly q 4 p - digitsPoly q 4 r ≠ 0 :=
    sub_ne_zero.mpr fun h => hne (digits_injective 4 hp hr h)
  have hc : (horner q 4 p z.val : ZMod q) = (horner q 4 r z.val : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff' (horner q 4 p z.val) (horner q 4 r z.val) q).mpr he
  rw [← digits_eval, ← digits_eval, ZMod.natCast_zmod_val] at hc
  rw [Multiset.mem_toFinset, mem_roots hn, IsRoot.def, eval_sub, sub_eq_zero]
  exact hc

lemma free_point {m q p : ℕ} [Fact q.Prime] (hq : 4 * m < q)
    (hp : p < m^5) (T : List ℕ) (ht : T.length ≤ m) (hne : p ∉ T) :
    ∃ x < q, ∀ r ∈ T, m^5 ≤ r ∨ ordinate q p x ≠ ordinate q r x := by
  let bad (r : ℕ) : Finset (ZMod q) :=
    (digitsPoly q 4 p - digitsPoly q 4 r).roots.toFinset
  have bound (r : ℕ) : (bad r).card ≤ 4 := by
    unfold bad
    refine (Multiset.toFinset_card_le _).trans ((card_roots' _).trans ?_)
    exact (natDegree_sub_le _ _).trans (max_le (digits_degree q 4 p) (digits_degree q 4 r))
  have few : (T.toFinset.biUnion bad).card < (Finset.univ : Finset (ZMod q)).card := by
    rw [Finset.card_univ, ZMod.card]
    calc
      _ ≤ T.toFinset.card * 4 :=
        Finset.card_biUnion_le_card_mul _ bad 4 (fun r _ => bound r)
      _ ≤ m * 4 := Nat.mul_le_mul_right 4 (T.toFinset_card_le.trans ht)
      _ < q := by omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card few
  refine ⟨z.val, z.val_lt, ?_⟩
  intro r hr
  rcases le_or_gt (m^5) r with h | h
  · exact Or.inl h
  right
  intro he
  have hpow : m^5 ≤ q^5 := Nat.pow_le_pow_left (by omega) 5
  have hpr : p ≠ r := by
    intro e
    exact hne (e.symm ▸ hr)
  apply hz
  exact Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr,
    collision_root (hp.trans_le hpow) (h.trans_le hpow) hpr z he⟩

end Polynomials

lemma pick_spec {m b p : ℕ} {T : List ℕ} (hm : 0 < m) (hp : p < m^5)
    (ht : T.length ≤ m) (hne : p ∉ T) :
    pick (m,b,p,T) < modulus m ∧ clearAt (m,b,p,T) (pick (m,b,p,T)) := by
  obtain ⟨hprime, hlo, _⟩ := modulus_spec hm
  let : Fact (modulus m).Prime := ⟨hprime⟩
  obtain ⟨x, hx, hgood⟩ := free_point hlo hp T ht hne
  have hx' : x ≤ modulus m - 1 := by omega
  have h : clearAt (m,b,p,T) x := hgood
  have hu : pick (m,b,p,T) ≤ modulus m - 1 :=
    Nat.findGreatest_le (P := clearAt (m,b,p,T)) _
  exact ⟨by omega, Nat.findGreatest_spec hx' h⟩

lemma ordinate_lt {q : ℕ} (hq : 0 < q) (p x : ℕ) : ordinate q p x < q :=
  Nat.mod_lt _ hq

lemma slot_bounds {m b p x : ℕ} (hm : 0 < m) (hx : x < modulus m) :
    b * (100 * m^2) ≤ slot m b p x ∧ slot m b p x < (b+1) * (100 * m^2) := by
  have hq := (modulus_spec hm).2.2
  have hcap : modulus m * modulus m ≤ 100 * m^2 := by
    calc
      _ ≤ (8 * m) * (8 * m) := Nat.mul_le_mul hq hq
      _ = 64 * m^2 := by ring
      _ ≤ 100 * m^2 := Nat.mul_le_mul_right _ (by decide : 64 ≤ 100)
  unfold slot
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [add_mul, one_mul]
  apply Nat.add_lt_add_left
  calc
    _ < modulus m + modulus m * x :=
      Nat.add_lt_add_right (ordinate_lt (Nat.zero_lt_of_lt hx) p x) _
    _ = modulus m * (x + 1) := by rw [mul_add, mul_one, Nat.add_comm]
    _ ≤ modulus m * modulus m := Nat.mul_le_mul_left _ hx
    _ ≤ 100 * m^2 := hcap

lemma slot_collision {m b p r x y : ℕ} (hq : 0 < modulus m)
    (he : slot m b r y = slot m b p x) :
    ordinate (modulus m) p x = ordinate (modulus m) r x := by
  unfold slot at he
  have h := Nat.add_left_cancel he
  have hyx := congrArg (fun v : ℕ => v / modulus m) h
  simp only [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ordinate_lt hq r y),
    Nat.div_eq_of_lt (ordinate_lt hq p x), Nat.zero_add] at hyx
  subst y
  exact (Nat.add_right_cancel h).symm

lemma select_spec (m b p : ℕ) (T : List ℕ) (hm : 0 < m) (hp : p < m^5)
    (ht : T.length ≤ m) (hne : p ∉ T) :
    let v := answer (Encodable.encode (m,b,p,T) + 1)
    b * (100*m^2) ≤ v ∧ v < (b+1) * (100*m^2) ∧
      v ∈ slots m b p ∧ ∀ r ∈ T, v ∉ slots m b r := by
  rw [answer_code]
  let x := pick (m,b,p,T)
  have hsel := pick_spec (b := b) hm hp ht hne
  have hx : x < modulus m := hsel.1
  have good : ∀ r ∈ T, m^5 ≤ r ∨
      ordinate (modulus m) p x ≠ ordinate (modulus m) r x := hsel.2
  obtain ⟨hlo, hhi⟩ := slot_bounds (b := b) (p := p) hm hx
  refine ⟨hlo, hhi, ?_, ?_⟩
  · rw [slots, if_pos hp]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, rfl⟩
  intro r hr hmem
  by_cases h : r < m^5
  · rw [slots, if_pos h] at hmem
    obtain ⟨y, _, he⟩ := Finset.mem_image.mp hmem
    have he' : slot m b r y = slot m b p x := he
    exact ((good r hr).resolve_left (not_le.mpr h))
      (slot_collision (Nat.zero_lt_of_lt hx) he')
  · rw [slots, if_neg h] at hmem
    exact Finset.notMem_empty _ hmem

end OMA.LocalSelectorH2

theorem OMA.solution : OMA.R_e_local_subquadratic_colouring_R1.H2 := by
  exact ⟨OMA.LocalSelectorH2.answer, 100, OMA.LocalSelectorH2.slots,
    OMA.LocalSelectorH2.answer_prim.to_comp, by decide, rfl, OMA.LocalSelectorH2.select_spec⟩
