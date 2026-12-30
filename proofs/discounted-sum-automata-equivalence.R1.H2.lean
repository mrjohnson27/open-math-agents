import OMAReductions.R_discounted_sum_automata_equivalence_R1
import Mathlib

-- Credit: @Qwert-ly

namespace DiscountTree

open OMA.S_discounted_sum_automata_equivalence
open Primrec

/- The ordinary encoding of a rational pairs the signed numerator code with
   the denominator. Its denumerable encoding counts the occupied positions
   strictly before that pair. We need the latter for Primrec. -/

def ic : ℤ → ℕ := Equiv.intEquivNat

lemma ic_pos (n : ℕ) : ic (.ofNat n) = 2 * n := rfl
lemma ic_neg (n : ℕ) : ic (.negSucc n) = 2 * n + 1 := rfl

lemma prIC : Primrec ic := Primrec.encode

lemma prAbs : Primrec Int.natAbs := by
  refine (nat_div.comp (Primrec.succ.comp prIC) (const 2)).of_eq ?_
  intro z
  change (ic z + 1) / 2 = z.natAbs
  cases z <;> simp only [ic_pos, ic_neg, Int.natAbs] <;> omega

lemma prPos : Primrec Int.toNat := by
  have h : Primrec fun z : ℤ => if ic z % 2 = 0 then z.natAbs else 0 :=
    Primrec.ite (Primrec.eq.comp (nat_mod.comp prIC (const 2)) (const 0)) prAbs (const 0)
  refine h.of_eq ?_
  intro z
  cases z with
  | ofNat n =>
    rw [ic_pos n]
    rw [Nat.mul_mod_right 2 n]
    simp
  | negSucc n =>
    rw [ic_neg n]
    have h : (2 * n + 1) % 2 = 1 := by rw [Nat.add_mod, Nat.mul_mod_right]
    rw [h]
    simp

lemma prNeg : Primrec fun z : ℤ => (-z).toNat := by
  refine (nat_sub.comp prAbs prPos).of_eq ?_
  intro z
  change z.natAbs - z.toNat = (-z).toNat
  omega

lemma prDvd : PrimrecRel fun a b : ℕ => a ∣ b := by
  have h : PrimrecRel fun a b : ℕ => b % a = 0 :=
    Primrec.eq.comp (nat_mod.comp snd fst) (const 0)
  exact h.of_eq fun _ _ => Nat.dvd_iff_mod_eq_zero.symm

lemma prGcd : Primrec₂ Nat.gcd := by
  have h : PrimrecRel fun p : ℕ × ℕ => fun d : ℕ => d ∣ p.1 ∧ d ∣ p.2 :=
    PrimrecPred.and (prDvd.comp snd (fst.comp fst)) (prDvd.comp snd (snd.comp fst))
  apply Primrec₂.mk
  refine (nat_findGreatest (nat_add.comp fst snd) h).of_eq ?_
  rintro ⟨a, b⟩
  change Nat.findGreatest (fun d => d ∣ a ∧ d ∣ b) (a + b) = a.gcd b
  have hd : a.gcd b ∣ a + b := dvd_add (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  by_cases hz : a + b = 0
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    simp [ha, hb]
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd,
    fun _ => ⟨Nat.gcd_dvd_left .., Nat.gcd_dvd_right ..⟩, ?_⟩
  rintro n hn _ ⟨h₁, h₂⟩
  have hp : 0 < a.gcd b := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hz)
  exact (not_le_of_gt hn) (Nat.le_of_dvd hp (Nat.dvd_gcd h₁ h₂))

def raw : ℚ → ℕ := Encodable.encode

lemma raw_eq (q : ℚ) : raw q = Nat.pair (ic q.num) q.den := by
  cases q
  rfl

def dense : ℚ → ℕ := @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable

lemma prDense : Primrec dense := Primrec.encode

lemma dense_inj : Function.Injective dense :=
  @Encodable.encode_injective ℚ (inferInstance : Primcodable ℚ).toEncodable

def occupied (n : ℕ) := n ∈ Set.range raw

local instance occDec : DecidablePred occupied := Encodable.decidableRangeEncode ℚ

def rank (n : ℕ) := (List.range n).countP (fun i => decide (occupied i))

lemma dense_eq (q : ℚ) : dense q = rank (raw q) := rfl

lemma unraw (q : ℚ) : Nat.unpair (raw q) = (ic q.num, q.den) := by
  rw [raw_eq, Nat.unpair_pair]

lemma unpack (z : ℤ) : Denumerable.ofNat ℤ (ic z) = z :=
  Denumerable.ofNat_encode z

lemma repack (n : ℕ) : ic (Denumerable.ofNat ℤ n) = n := by
  change Encodable.encode (Denumerable.ofNat ℤ n) = n
  exact Denumerable.encode_ofNat n

lemma occ_iff (n : ℕ) : occupied n ↔
    0 < n.unpair.2 ∧ (Denumerable.ofNat ℤ n.unpair.1).natAbs.gcd n.unpair.2 = 1 := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [unraw]
    change 0 < q.den ∧ (Denumerable.ofNat ℤ (ic q.num)).natAbs.gcd q.den = 1
    rw [unpack]
    exact ⟨Nat.pos_of_ne_zero q.den_nz, q.reduced⟩
  · rintro ⟨hd, hg⟩
    refine ⟨⟨Denumerable.ofNat ℤ n.unpair.1, n.unpair.2, Nat.ne_of_gt hd, hg⟩, ?_⟩
    rw [raw_eq]
    change Nat.pair (ic (Denumerable.ofNat ℤ n.unpair.1)) n.unpair.2 = n
    rw [repack, Nat.pair_unpair]

lemma prOcc : PrimrecPred occupied := by
  have hn := prAbs.comp ((Primrec.ofNat ℤ).comp (fst.comp Primrec.unpair))
  have hd := snd.comp Primrec.unpair
  exact ((nat_lt.comp (const 0) hd).and
    (Primrec.eq.comp (prGcd.comp hn hd) (const 1))).of_eq fun n => (occ_iff n).symm

lemma prRank : Primrec rank := by
  refine (list_length.comp ((listFilter prOcc).comp list_range)).of_eq ?_
  intro n
  unfold rank
  rw [List.countP_eq_length_filter]

lemma rank_mono : Monotone rank := by
  apply monotone_nat_of_le_succ
  intro n
  unfold rank
  rw [List.range_succ, List.countP_append]
  exact Nat.le_add_right ..

lemma rank_lt {n m : ℕ} (ho : occupied n) (hlt : n < m) : rank n < rank m := by
  refine lt_of_lt_of_le ?_ (rank_mono (show n + 1 ≤ m from hlt))
  simp [rank, List.range_succ, ho]

lemma unit_occ (i : ℕ) : occupied (Nat.pair i 1) := by
  rw [occ_iff, Nat.unpair_pair]
  simp

lemma rank_unit (i : ℕ) : i ≤ rank (Nat.pair i 1) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih
      (rank_lt (unit_occ i) (Nat.pair_lt_pair_left 1 (Nat.lt_succ_self i))))

lemma raw_bound (q : ℚ) : raw q ≤ Nat.pair (dense q) 1 := by
  by_contra! h
  have hlt := rank_lt (unit_occ (dense q)) h
  rw [← dense_eq q] at hlt
  exact (not_lt_of_ge (rank_unit (dense q))) hlt

lemma prRaw : Primrec raw := by
  refine Primrec.of_graph ⟨_, Primrec₂.natPair.comp prDense (const 1), raw_bound⟩ ?_
  have h : PrimrecRel fun q : ℚ => fun n : ℕ => occupied n ∧ dense q = rank n :=
    PrimrecPred.and (prOcc.comp snd) (Primrec.eq.comp (prDense.comp fst) (prRank.comp snd))
  refine h.of_eq ?_
  intro q n
  constructor
  · rintro ⟨⟨r, rfl⟩, he⟩
    rw [← dense_eq] at he
    exact congrArg raw (dense_inj he)
  · rintro rfl
    exact ⟨⟨q, rfl⟩, dense_eq q⟩

lemma prNum : Primrec Rat.num := by
  refine ((Primrec.ofNat ℤ).comp (fst.comp (Primrec.unpair.comp prRaw))).of_eq ?_
  intro q
  rw [unraw]
  exact unpack _

lemma prDen : Primrec Rat.den := by
  refine (snd.comp (Primrec.unpair.comp prRaw)).of_eq ?_
  intro q
  rw [unraw]

abbrev Edge := ℕ × ℕ × ℚ × ℕ

/- Validity is a bounded test, including the check for missing edges. -/

lemma prValid : PrimrecRel Valid := by
  have bounds : PrimrecRel fun t : Edge => fun x : ℕ × Aut =>
      t.1 < x.2.1 ∧ t.2.1 < x.1 ∧ t.2.2.2 < x.2.1 :=
    PrimrecPred.and (nat_lt.comp (fst.comp fst) (fst.comp (snd.comp snd)))
      (.and (nat_lt.comp (fst.comp (snd.comp fst)) (fst.comp snd))
        (nat_lt.comp (snd.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp snd))))
  have edge : PrimrecRel fun t : Edge => fun p : ℕ × ℕ => t.1 = p.1 ∧ t.2.1 = p.2 :=
    PrimrecPred.and (Primrec.eq.comp (fst.comp fst) (fst.comp snd))
      (Primrec.eq.comp (fst.comp (snd.comp fst)) (snd.comp snd))
  have letter : PrimrecRel fun a : ℕ => fun p : ℕ × List Edge =>
      ∃ t ∈ p.2, t.1 = p.1 ∧ t.2.1 = a :=
    edge.exists_mem_list.comp (snd.comp snd) ((fst.comp snd).pair fst)
  have hbound : PrimrecRel fun n : ℕ => fun p : ℕ × List Edge =>
      ∀ a < n, ∃ t ∈ p.2, t.1 = p.1 ∧ t.2.1 = a := by
    have hmem := PrimrecRel.forall_mem_list letter
    refine PrimrecRel.of_eq (r := fun (n : ℕ) (p : ℕ × List Edge) =>
        ∀ a ∈ List.range n, ∃ t ∈ p.2, t.1 = p.1 ∧ t.2.1 = a) ?_ ?_
    · exact PrimrecRel.comp hmem (list_range.comp fst) snd
    · intro n p
      simp
  have state : PrimrecRel fun q : ℕ => fun x : ℕ × Aut =>
      ∀ a < x.1, ∃ t ∈ x.2.2, t.1 = q ∧ t.2.1 = a := by
    have hf : Primrec fun y : ℕ × (ℕ × Aut) => y.2.1 := fst.comp snd
    have hg : Primrec fun y : ℕ × (ℕ × Aut) => (y.1, y.2.2.2) :=
      fst.pair (snd.comp (snd.comp snd))
    exact PrimrecRel.comp hbound hf hg
  have stateLt : PrimrecRel fun n : ℕ => fun x : ℕ × Aut =>
      ∀ q < n, ∀ a < x.1, ∃ t ∈ x.2.2, t.1 = q ∧ t.2.1 = a := by
    have hmem := PrimrecRel.forall_mem_list state
    refine PrimrecRel.of_eq (r := fun (n : ℕ) (x : ℕ × Aut) =>
        ∀ q ∈ List.range n, ∀ a < x.1, ∃ t ∈ x.2.2, t.1 = q ∧ t.2.1 = a) ?_ ?_
    · exact PrimrecRel.comp hmem (list_range.comp fst) snd
    · intro n x
      simp
  exact PrimrecPred.and (nat_lt.comp (const 0) (fst.comp snd))
    (.and (bounds.forall_mem_list.comp (snd.comp snd) Primrec.id)
      (PrimrecRel.comp stateLt (fst.comp snd) Primrec.id))

lemma prDiscount : PrimrecPred fun lam : ℚ => 1 < lam := by
  refine (nat_lt.comp prDen (prPos.comp prNum)).of_eq ?_
  intro lam
  rw [show 1 < lam ↔ ¬ lam ≤ 1 from not_le.symm, ← Rat.num_le_denom_iff]
  omega

/- A cost (p, m, d) represents (p - m) / d. Keeping both parts of
   the numerator lets the arithmetic use only natural sums and products. -/

abbrev Cost := ℕ × ℕ × ℕ

def value (c : Cost) : ℚ := ((c.1 : ℚ) - c.2.1) / c.2.2

def pack (w : ℚ) : Cost := (w.num.toNat, (-w.num).toNat, w.den)

def discount (lam : ℚ) (c : Cost) : Cost :=
  (c.1 * lam.den, c.2.1 * lam.den, c.2.2 * lam.num.toNat)

def plus (x y : Cost) : Cost :=
  (x.1 * y.2.2 + x.2.2 * y.1, x.2.1 * y.2.2 + x.2.2 * y.2.1, x.2.2 * y.2.2)

def charge (lam wt : ℚ) (c : Cost) : Cost := plus (pack wt) (discount lam c)

lemma prPack : Primrec pack :=
  (prPos.comp prNum).pair ((prNeg.comp prNum).pair prDen)

lemma prDisc : Primrec₂ discount := by
  apply Primrec₂.mk
  have hd : Primrec fun x : ℚ × Cost => x.1.den := prDen.comp fst
  exact (nat_mul.comp (fst.comp snd) hd).pair
    ((nat_mul.comp (fst.comp (snd.comp snd)) hd).pair
      (nat_mul.comp (snd.comp (snd.comp snd)) (prPos.comp (prNum.comp fst))))

lemma prPlus : Primrec₂ plus := by
  apply Primrec₂.mk
  have d : Primrec fun x : Cost => x.2.2 := snd.comp snd
  have m : Primrec fun x : Cost => x.2.1 := fst.comp snd
  exact (nat_add.comp (nat_mul.comp (fst.comp fst) (d.comp snd))
    (nat_mul.comp (d.comp fst) (fst.comp snd))).pair
    ((nat_add.comp (nat_mul.comp (m.comp fst) (d.comp snd))
      (nat_mul.comp (d.comp fst) (m.comp snd))).pair (nat_mul.comp (d.comp fst) (d.comp snd)))

lemma prCharge : Primrec₂ fun p : ℚ × ℚ => charge p.1 p.2 := by
  apply Primrec₂.mk
  exact prPlus.comp (prPack.comp (snd.comp fst)) (prDisc.comp (fst.comp fst) snd)

lemma value_pack (w : ℚ) : value (pack w) = w := by
  have hz : (w.num.toNat : ℤ) - ((-w.num).toNat : ℤ) = w.num := by omega
  have h := congrArg (fun z : ℤ => (z : ℚ)) hz
  simp only [Int.cast_sub, Int.cast_natCast] at h
  change ((w.num.toNat : ℚ) - (-w.num).toNat) / w.den = w
  rw [h, Rat.num_div_den]

lemma value_discount {lam : ℚ} (hl : 1 < lam) (c : Cost) :
    value (discount lam c) = value c / lam := by
  have hn : 0 < lam.num := Rat.num_pos.mpr (lt_trans zero_lt_one hl)
  have he : (lam.num.toNat : ℚ) = (lam.num : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]
  have hi : lam⁻¹ = (lam.den : ℚ) / (lam.num : ℚ) := by
    rw [← inv_div, Rat.num_div_den]
  rw [div_eq_mul_inv, hi]
  simp only [value, discount, Nat.cast_mul, he, ← sub_mul, div_mul_div_comm]

lemma value_plus {x y : Cost} (hx : 0 < x.2.2) (hy : 0 < y.2.2) :
    value (plus x y) = value x + value y := by
  have h₁ : (x.2.2 : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have h₂ : (y.2.2 : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [value, plus, Nat.cast_add, Nat.cast_mul]
  rw [div_add_div _ _ h₁ h₂]
  ring

lemma charge_spec {lam : ℚ} (hl : 1 < lam) (wt : ℚ) {c : Cost} (hc : 0 < c.2.2) :
    0 < (charge lam wt c).2.2 ∧ value (charge lam wt c) = wt + value c / lam := by
  have hn : 0 < lam.num := Rat.num_pos.mpr (lt_trans zero_lt_one hl)
  have hp : 0 < (pack wt).2.2 := Nat.pos_of_ne_zero wt.den_nz
  have hd : 0 < (discount lam c).2.2 :=
    Nat.mul_pos hc (show 0 < lam.num.toNat by omega)
  exact ⟨Nat.mul_pos hp hd, by rw [charge, value_plus hp hd, value_pack, value_discount hl]⟩

lemma value_nonpos {c : Cost} (hc : 0 < c.2.2) :
    value c ≤ 0 ↔ c.1 ≤ c.2.1 := by
  have hd : (0 : ℚ) < c.2.2 := by exact_mod_cast hc
  rw [value, div_le_iff₀ hd, zero_mul, sub_nonpos]
  simp

/- Each entry stores a starting state and the cost of one run on
   the suffix already processed. -/

abbrev Entry := ℕ × Cost
abbrev Machine := ℚ × Aut
abbrev Layer := ℕ × List Entry

def initial (s : ℕ) : List Entry :=
  (List.range s).map fun q => (q, (0, 0, 1))

def extendEdge (p : ℚ × Layer) (e : Edge) : List Entry :=
  (p.2.2.filter fun u => decide (e.2.1 = p.2.1 ∧ e.2.2.2 = u.1)).map fun u =>
    (e.1, charge p.1 e.2.2.1 u.2)

def advance (m : Machine) (p : Layer) : List Entry :=
  m.2.2.flatMap (extendEdge (m.1, p))

def runs (w : List ℕ) (m : Machine) : List Entry :=
  w.foldr (fun a xs => advance m (a, xs)) (initial m.2.1)

lemma prInitial : Primrec initial := by
  have h : Primrec₂ fun _ : ℕ => fun q : ℕ => (q, ((0, 0, 1) : Cost)) := by
    apply Primrec₂.mk
    exact snd.pair (const (0, 0, 1))
  exact list_map list_range h

lemma prExtendEdge : Primrec₂ extendEdge := by
  have ok : PrimrecRel fun u : Entry => fun p : ℕ × Edge =>
      p.2.2.1 = p.1 ∧ p.2.2.2.2 = u.1 :=
    PrimrecPred.and
      (Primrec.eq.comp (fst.comp (snd.comp (snd.comp snd))) (fst.comp snd))
      (Primrec.eq.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))) (fst.comp fst))
  have make : Primrec₂ fun p : ℚ × Edge => fun u : Entry =>
      (p.2.1, charge p.1 p.2.2.2.1 u.2) := by
    apply Primrec₂.mk
    have wt : Primrec fun e : Edge => e.2.2.1 := fst.comp (snd.comp snd)
    exact (fst.comp (snd.comp fst)).pair
      (prCharge.comp ((fst.comp fst).pair (wt.comp (snd.comp fst))) (snd.comp snd))
  apply Primrec₂.mk
  have args : Primrec fun x : (ℚ × Layer) × Edge => (x.1.1, x.2) :=
    (fst.comp fst).pair snd
  have keep : Primrec fun x : (ℚ × Layer) × Edge =>
      x.1.2.2.filter fun u => decide (x.2.2.1 = x.1.2.1 ∧ x.2.2.2.2 = u.1) :=
    ok.listFilter.comp (snd.comp (snd.comp fst)) ((fst.comp (snd.comp fst)).pair snd)
  exact list_map keep (make.comp (args.comp fst) snd).to₂

lemma prAdvance : Primrec₂ advance := by
  apply Primrec₂.mk
  have p : Primrec fun x : Machine × Layer => (x.1.1, x.2) := (fst.comp fst).pair snd
  exact list_flatMap (snd.comp (snd.comp fst)) (prExtendEdge.comp (p.comp fst) snd).to₂

lemma prRuns : Primrec₂ runs := by
  apply Primrec₂.mk
  have step : Primrec₂ fun x : List ℕ × Machine => advance x.2 := by
    apply Primrec₂.mk
    exact prAdvance.comp (snd.comp fst) snd
  exact list_foldr fst (prInitial.comp (fst.comp (snd.comp snd))) step

lemma runs_cons (a : ℕ) (w : List ℕ) (m : Machine) :
    runs (a :: w) m = advance m (a, runs w m) := rfl

lemma runs_sound {lam : ℚ} (hl : 1 < lam) (C : Aut) (w : List ℕ)
    {u : Entry} (hu : u ∈ runs w (lam, C)) :
    0 < u.2.2.2 ∧ RunVal C.2 lam u.1 w (value u.2) := by
  induction w generalizing u with
  | nil =>
    change u ∈ initial C.1 at hu
    unfold initial at hu
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hu
    refine ⟨Nat.zero_lt_one, ?_⟩
    change RunVal C.2 lam q [] (value (0, 0, 1))
    simpa [value] using RunVal.nil (T := C.2) (lam := lam) q
  | cons a w ih =>
    rw [runs_cons, advance] at hu
    obtain ⟨⟨q, b, wt, r⟩, he, hu⟩ := List.mem_flatMap.mp hu
    unfold extendEdge at hu
    obtain ⟨⟨s, c⟩, hs, rfl⟩ := List.mem_map.mp hu
    obtain ⟨ht, hmatch⟩ := List.mem_filter.mp hs
    have h : b = a ∧ r = s := of_decide_eq_true hmatch
    obtain ⟨hb, hs'⟩ := h
    subst b s
    obtain ⟨hc, hr⟩ := ih ht
    obtain ⟨hp, hv⟩ := charge_spec hl wt (c := c) hc
    refine ⟨hp, ?_⟩
    change RunVal C.2 lam q (a :: w) (value (charge lam wt c))
    rw [hv]
    exact RunVal.cons he hr

lemma runs_complete {lam : ℚ} (hl : 1 < lam) {l : ℕ} {C : Aut} (hC : Valid l C)
    {q : ℕ} {w : List ℕ} {y : ℚ} (hr : RunVal C.2 lam q w y) (hq : q < C.1) :
    ∃ c : Cost, (q, c) ∈ runs w (lam, C) ∧ value c = y := by
  induction hr with
  | nil q =>
    refine ⟨(0, 0, 1), ?_, by simp [value]⟩
    change (q, (0, 0, 1)) ∈ initial C.1
    exact List.mem_map.mpr ⟨q, List.mem_range.mpr hq, rfl⟩
  | @cons q a r wt v w he _ ih =>
    obtain ⟨c, hc, hv⟩ := ih (hC.2.1 _ he).2.2
    have hp : 0 < c.2.2 := (runs_sound hl C w hc).1
    refine ⟨charge lam wt c, ?_, by rw [(charge_spec hl wt (c := c) hp).2, hv]⟩
    rw [runs_cons, advance]
    refine List.mem_flatMap.mpr ⟨(q, a, wt, r), he, ?_⟩
    unfold extendEdge
    refine List.mem_map.mpr ⟨(r, c), List.mem_filter.mpr ⟨hc, ?_⟩, rfl⟩
    exact decide_eq_true ⟨rfl, rfl⟩

def accepts (w : List ℕ) (m : Machine) : Prop :=
  ∃ u ∈ runs w m, u.1 = 0 ∧ u.2.1 ≤ u.2.2.1

lemma prAccepts : PrimrecRel accepts := by
  have h : PrimrecPred fun u : Entry => u.1 = 0 ∧ u.2.1 ≤ u.2.2.1 :=
    PrimrecPred.and (Primrec.eq.comp fst (const 0))
      (nat_le.comp (fst.comp snd) (fst.comp (snd.comp snd)))
  exact h.exists_mem_list.comp (prRuns.comp fst snd)

lemma accepts_iff {lam : ℚ} (hl : 1 < lam) {l : ℕ} {C : Aut} (hC : Valid l C)
    (w : List ℕ) :
    accepts w (lam, C) ↔ ∃ y, RunVal C.2 lam 0 w y ∧ y ≤ 0 := by
  constructor
  · rintro ⟨⟨q, c⟩, hu, hq, hle⟩
    change q = 0 at hq
    subst q
    obtain ⟨hp, hr⟩ := runs_sound hl C w hu
    exact ⟨value c, hr, (value_nonpos (c := c) hp).mpr hle⟩
  · rintro ⟨y, hy, hle⟩
    obtain ⟨c, hc, rfl⟩ := runs_complete hl hC hy hC.1
    exact ⟨(0, c), hc, rfl, (value_nonpos (c := c) (runs_sound hl C w hc).1).mp hle⟩

/- One more level consists of the empty word and every possible
   first letter followed by a word from the previous level. -/

abbrev Words := List (List ℕ)

def grow (l : ℕ) (ws : Words) : Words :=
  [] :: (List.range l).flatMap fun a => ws.map (List.cons a)

def words (l n : ℕ) : Words := (grow l)^[n] [[]]

lemma prGrow : Primrec₂ grow := by
  have prepend : Primrec₂ fun x : ℕ × Words => fun a : ℕ => x.2.map (List.cons a) := by
    apply Primrec₂.mk
    have h : Primrec₂ fun x : (ℕ × Words) × ℕ => fun w : List ℕ => x.2 :: w := by
      apply Primrec₂.mk
      exact list_cons.comp (snd.comp fst) snd
    exact list_map (snd.comp fst) h
  apply Primrec₂.mk
  exact list_cons.comp (const []) (list_flatMap (list_range.comp fst) prepend)

lemma prWords : Primrec₂ words := by
  apply Primrec₂.mk
  have h : Primrec₂ fun x : ℕ × ℕ => grow x.1 := by
    apply Primrec₂.mk
    exact prGrow.comp (fst.comp fst) snd
  exact nat_iterate snd (const [[]]) h

lemma mem_words (l n : ℕ) (w : List ℕ) :
    w ∈ words l n ↔ (∀ a ∈ w, a < l) ∧ w.length ≤ n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
    have hw : words l (n + 1) = grow l (words l n) := by
      unfold words
      rw [Function.iterate_succ_apply']
    rw [hw]
    cases w with
    | nil => simp [grow]
    | cons a w =>
      rw [grow, List.mem_cons, List.forall_mem_cons, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro (he | hm)
        · cases he
        obtain ⟨b, hb, hm⟩ := List.mem_flatMap.mp hm
        obtain ⟨v, hv, he⟩ := List.mem_map.mp hm
        obtain ⟨hba, hvw⟩ := List.cons.inj he
        subst b v
        obtain ⟨hw, hn⟩ := (ih w).mp hv
        exact ⟨⟨List.mem_range.mp hb, hw⟩, hn⟩
      · rintro ⟨⟨ha, hw⟩, hn⟩
        exact Or.inr (List.mem_flatMap.mpr ⟨a, List.mem_range.mpr ha,
          List.mem_map.mpr ⟨w, (ih w).mpr ⟨hw, hn⟩, rfl⟩⟩)

abbrev Input := (ℚ × ℕ × Aut) × ℕ

def passes (x : Input) : Prop :=
  1 < x.1.1 ∧ Valid x.1.2.1 x.1.2.2 ∧
    ∀ w ∈ words x.1.2.1 x.2, accepts w (x.1.1, x.1.2.2)

lemma prPasses : PrimrecPred passes := by
  have lam : Primrec fun x : Input => x.1.1 := fst.comp fst
  have l : Primrec fun x : Input => x.1.2.1 := fst.comp (snd.comp fst)
  have aut : Primrec fun x : Input => x.1.2.2 := snd.comp (snd.comp fst)
  exact PrimrecPred.and (prDiscount.comp lam)
    (.and (prValid.comp l aut)
      (prAccepts.forall_mem_list.comp (prWords.comp l snd) (lam.pair aut)))

section
open Classical

noncomputable def test (x : Input) : Bool := decide (passes x)

lemma prTest : Primrec test := prPasses.decide

lemma test_spec (lam : ℚ) (l : ℕ) (C : Aut) (n : ℕ) :
    test ((lam, l, C), n) = true ↔
      1 < lam ∧ Valid l C ∧
        ∀ w : List ℕ, (∀ z ∈ w, z < l) → w.length ≤ n →
          ∃ y, RunVal C.2 lam 0 w y ∧ y ≤ 0 := by
  rw [test, decide_eq_true_eq]
  constructor
  · rintro ⟨hl, hC, h⟩
    refine ⟨hl, hC, ?_⟩
    intro w hw hn
    exact (accepts_iff hl hC w).mp (h w ((mem_words l n w).mpr ⟨hw, hn⟩))
  · rintro ⟨hl, hC, h⟩
    refine ⟨hl, hC, ?_⟩
    intro w hw
    obtain ⟨ha, hn⟩ := (mem_words l n w).mp hw
    exact (accepts_iff hl hC w).mpr (h w ha hn)

end
end DiscountTree

theorem OMA.solution : OMA.R_discounted_sum_automata_equivalence_R1.H2 := by
  exact ⟨DiscountTree.test, DiscountTree.prTest.to_comp, DiscountTree.test_spec⟩
