import OMAReductions.R_discounted_sum_automata_equivalence_R1
import Mathlib

-- Credit: @Qwert-ly

namespace DiscountTable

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
    have hc : ic (Int.ofNat n) % 2 = 0 := by rw [ic_pos]; omega
    rw [if_pos hc]
    rfl
  | negSucc n =>
    have hne : ic (Int.negSucc n) % 2 ≠ 0 := by rw [ic_neg]; omega
    rw [if_neg hne]
    rfl

lemma prNeg : Primrec fun z : ℤ => (-z).toNat := by
  refine (nat_sub.comp prAbs prPos).of_eq ?_
  intro z
  change z.natAbs - z.toNat = (-z).toNat
  omega

lemma prDiff : Primrec₂ fun a b : ℕ => (a : ℤ) - (b : ℤ) := by
  have h : Primrec fun p : ℕ × ℕ =>
      if p.2 ≤ p.1 then 2 * (p.1 - p.2) else 2 * (p.2 - p.1) - 1 :=
    Primrec.ite (nat_le.comp snd fst) (nat_mul.comp (const 2) (nat_sub.comp fst snd))
      (nat_sub.comp (nat_mul.comp (const 2) (nat_sub.comp snd fst)) (const 1))
  apply Primrec₂.mk
  apply Primrec.encode_iff.mp
  refine h.of_eq ?_
  rintro ⟨a, b⟩
  change (if b ≤ a then 2 * (a - b) else 2 * (b - a) - 1) = ic ((a : ℤ) - (b : ℤ))
  by_cases hba : b ≤ a
  · have hz : ((a : ℤ) - (b : ℤ)) = Int.ofNat (a - b) := (Int.ofNat_sub hba).symm
    rw [if_pos hba, hz, ic_pos]
  · have hab : a < b := by omega
    have hz : ((a : ℤ) - (b : ℤ)) = Int.negSucc (b - a - 1) := by
      rw [Int.negSucc_eq]
      omega
    rw [if_neg hba, hz, ic_neg]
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

/- Integer arithmetic as differences of naturals. Only exact signed
   division is required in lowest-term normalization. -/

lemma splitZ (z : ℤ) : (z.toNat : ℤ) - ((-z).toNat : ℤ) = z := by omega

lemma prScale : Primrec₂ fun z : ℤ => fun d : ℕ => z * d := by
  apply Primrec₂.mk
  refine (prDiff.comp (nat_mul.comp (prPos.comp fst) snd)
    (nat_mul.comp (prNeg.comp fst) snd)).of_eq ?_
  rintro ⟨z, d⟩
  change ((z.toNat * d : ℕ) : ℤ) - (((-z).toNat * d : ℕ) : ℤ) = z * d
  rw [Nat.cast_mul, Nat.cast_mul, ← sub_mul, splitZ]

lemma prZSub : Primrec₂ fun x y : ℤ => x - y := by
  apply Primrec₂.mk
  refine (prDiff.comp (nat_add.comp (prPos.comp fst) (prNeg.comp snd))
    (nat_add.comp (prNeg.comp fst) (prPos.comp snd))).of_eq ?_
  rintro ⟨x, y⟩
  change ((x.toNat + (-y).toNat : ℕ) : ℤ) - (((-x).toNat + y.toNat : ℕ) : ℤ) = x - y
  omega

def quotient (z : ℤ) (d : ℕ) : ℤ :=
  ((z.toNat / d : ℕ) : ℤ) - (((-z).toNat / d : ℕ) : ℤ)

lemma prQuot : Primrec₂ quotient :=
  prDiff.comp (nat_div.comp (prPos.comp fst) snd) (nat_div.comp (prNeg.comp fst) snd)

lemma quotient_eq (z : ℤ) (d : ℕ) (h : (d : ℤ) ∣ z) : quotient z d = z / d := by
  unfold quotient
  rw [Int.natCast_ediv, Int.natCast_ediv]
  rcases le_total 0 z with hz | hz
  · rw [Int.toNat_of_nonneg hz, Int.toNat_of_nonpos (neg_nonpos.mpr hz)]
    simp
  · rw [Int.toNat_of_nonpos hz, Int.toNat_of_nonneg (neg_nonneg.mpr hz),
      Int.neg_ediv_of_dvd h]
    simp

def normalCode (z : ℤ) (d : ℕ) : ℕ :=
  let g := z.natAbs.gcd d
  Nat.pair (ic (quotient z g)) (d / g)

lemma prNormal : Primrec₂ normalCode := by
  have hg : Primrec fun x : ℤ × ℕ => x.1.natAbs.gcd x.2 := prGcd.comp (prAbs.comp fst) snd
  exact Primrec₂.natPair.comp (prIC.comp (prQuot.comp fst hg)) (nat_div.comp snd hg)

lemma normal_eq (z : ℤ) (d : ℕ) (hd : d ≠ 0) :
    normalCode z d = raw (Rat.normalize z d hd) := by
  have hg : ((z.natAbs.gcd d : ℕ) : ℤ) ∣ z :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left ..)
  rw [raw_eq, Rat.num_normalize, Rat.den_normalize]
  simp only [normalCode, quotient_eq z _ hg]

lemma prSub : Primrec₂ fun x y : ℚ => x - y := by
  have hn : Primrec fun p : ℚ × ℚ => p.1.num * p.2.den - p.2.num * p.1.den :=
    prZSub.comp (prScale.comp (prNum.comp fst) (prDen.comp snd))
      (prScale.comp (prNum.comp snd) (prDen.comp fst))
  have hd : Primrec fun p : ℚ × ℚ => p.1.den * p.2.den :=
    nat_mul.comp (prDen.comp fst) (prDen.comp snd)
  apply Primrec₂.mk
  apply Primrec.encode_iff.mp
  refine (prRank.comp (prNormal.comp hn hd)).of_eq ?_
  rintro ⟨x, y⟩
  change rank (normalCode (x.num * y.den - y.num * x.den) (x.den * y.den)) = dense (x - y)
  rw [dense_eq, Rat.sub_def, normal_eq _ _ (Nat.mul_ne_zero x.den_nz y.den_nz)]

abbrev Edge := ℕ × ℕ × ℚ × ℕ
abbrev Input := ℕ × Aut × Aut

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
  have state : PrimrecRel fun q : ℕ => fun x : ℕ × Aut =>
      ∀ a < x.1, ∃ t ∈ x.2.2, t.1 = q ∧ t.2.1 = a := by
    have h : PrimrecRel fun q : ℕ => fun x : ℕ × Aut =>
        ∀ a ∈ List.range x.1, ∃ t ∈ x.2.2, t.1 = q ∧ t.2.1 = a :=
      letter.forall_mem_list.comp
        (list_range.comp (fst.comp snd))
        (fst.pair (snd.comp (snd.comp snd)))
    exact h.of_eq fun q x => by simp
  have allStates : PrimrecPred fun p : ℕ × Aut =>
      ∀ q < p.2.1, ∀ a < p.1, ∃ t ∈ p.2.2, t.1 = q ∧ t.2.1 = a := by
    have h : PrimrecPred fun p : ℕ × Aut =>
        ∀ q ∈ List.range p.2.1, ∀ a < p.1, ∃ t ∈ p.2.2, t.1 = q ∧ t.2.1 = a :=
      state.forall_mem_list.comp (list_range.comp (fst.comp snd)) Primrec.id
    exact h.of_eq fun _ => by simp
  exact PrimrecPred.and (nat_lt.comp (const 0) (fst.comp snd))
    (.and (bounds.forall_mem_list.comp (snd.comp snd) Primrec.id) allStates)

def outgoing (B : Aut) (b : ℕ) : List Edge :=
  B.2.filter fun t => decide (t.1 = b)

lemma prOut : Primrec₂ outgoing := by
  have h : PrimrecRel fun t : Edge => fun b : ℕ => t.1 = b :=
    Primrec.eq.comp (fst.comp fst) snd
  exact h.listFilter.comp (snd.comp fst) snd

def pick (B : Aut) (b z : ℕ) : Edge :=
  let L := outgoing B b
  L[z]?.getD (L[0]?.getD default)

lemma prPick : Primrec₂ fun B : Aut => fun p : ℕ × ℕ => pick B p.1 p.2 := by
  have hl : Primrec fun x : Aut × ℕ × ℕ => outgoing x.1 x.2.1 :=
    prOut.comp fst (fst.comp snd)
  exact option_getD.comp (list_getElem?.comp hl (snd.comp snd))
    (option_getD.comp (list_getElem?.comp hl (const 0)) (const default))

lemma mem_out {B : Aut} {b : ℕ} {e : Edge} :
    e ∈ outgoing B b ↔ e ∈ B.2 ∧ e.1 = b := by
  simp [outgoing]

lemma pick_mem {k : ℕ} {B : Aut} (hb : Valid k B) {b z : ℕ}
    (h : b < B.1) (hz : z < B.2.length) : pick B b z ∈ outgoing B b := by
  obtain ⟨t, ht⟩ := List.length_pos_iff_exists_mem.mp (Nat.zero_lt_of_lt hz)
  have hk := (hb.2.1 t ht).2.1
  obtain ⟨e, he, heq, _⟩ := hb.2.2 b h _ hk
  have h0 : 0 < (outgoing B b).length :=
    List.length_pos_of_mem (mem_out.mpr ⟨he, heq⟩)
  simp only [pick]
  cases hi : (outgoing B b)[z]? with
  | some v => exact List.mem_of_getElem? hi
  | none =>
    have ha : (outgoing B b)[0]? = some ((outgoing B b)[0]'h0) :=
      List.getElem?_eq_some_iff.mpr ⟨h0, rfl⟩
    rw [ha]
    exact List.mem_of_getElem? ha

lemma pick_covers {B : Aut} {e : Edge} (he : e ∈ B.2) :
    ∃ z < B.2.length, pick B e.1 z = e := by
  have h : e ∈ outgoing B e.1 := mem_out.mpr ⟨he, rfl⟩
  obtain ⟨z, hz⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp hz
  have hle : (outgoing B e.1).length ≤ B.2.length := List.length_filter_le _ _
  refine ⟨z, lt_of_lt_of_le hlt hle, ?_⟩
  simp [pick, hz]

/- Use b as the low digit of the product state. -/

def index (n a b : ℕ) : ℕ := b + n * a

lemma index_lt {n m a b : ℕ} (ha : a < m) (hb : b < n) : index n a b < n * m := by
  have h := Nat.mul_le_mul_left n (show a + 1 ≤ m from ha)
  rw [Nat.mul_succ] at h
  unfold index
  omega

lemma index_surj {n m x : ℕ} (hn : 0 < n) (hx : x < n * m) :
    ∃ a < m, ∃ b < n, index n a b = x := by
  refine ⟨x / n, ?_, x % n, Nat.mod_lt _ hn, Nat.mod_add_div ..⟩
  exact (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [Nat.mul_comm])

lemma index_inj {n a b i j : ℕ} (hb : b < n) (hj : j < n)
    (h : index n a b = index n i j) : a = i ∧ b = j := by
  have hn : 0 < n := Nat.zero_lt_of_lt hb
  unfold index at h
  have h₁ := congrArg (fun x => x / n) h
  have h₂ := congrArg (fun x => x % n) h
  simp only [Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hj,
    zero_add] at h₁
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hj] at h₂
  exact ⟨h₁, h₂⟩

def make (n b z : ℕ) (e t : Edge) : Edge :=
  (index n t.1 b, z, t.2.2.1 - e.2.2.1, index n t.2.2.2 e.2.2.2)

def row (A B : Aut) (b z : ℕ) : List Edge :=
  let e := pick B b z
  (A.2.filter fun t => decide (t.2.1 = e.2.1)).map (make B.1 b z e)

def table (A B : Aut) : List Edge :=
  (List.range B.1).flatMap fun b =>
    (List.range B.2.length).flatMap fun z => row A B b z

def product (A B : Aut) : Aut := (B.1 * A.1, table A B)

lemma prMake : Primrec₂ fun x : ℕ × ℕ × ℕ × Edge => make x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  apply Primrec₂.mk
  have pn : Primrec fun x : (ℕ × ℕ × ℕ × Edge) × Edge => x.1.1 := fst.comp fst
  have pb : Primrec fun x : (ℕ × ℕ × ℕ × Edge) × Edge => x.1.2.1 :=
    fst.comp (snd.comp fst)
  have pz : Primrec fun x : (ℕ × ℕ × ℕ × Edge) × Edge => x.1.2.2.1 :=
    fst.comp (snd.comp (snd.comp fst))
  have pe : Primrec fun x : (ℕ × ℕ × ℕ × Edge) × Edge => x.1.2.2.2 :=
    snd.comp (snd.comp (snd.comp fst))
  have wt : Primrec fun e : Edge => e.2.2.1 := fst.comp (snd.comp snd)
  have dst : Primrec fun e : Edge => e.2.2.2 := snd.comp (snd.comp snd)
  exact (nat_add.comp pb (nat_mul.comp pn (fst.comp snd))).pair
    (pz.pair ((prSub.comp (wt.comp snd) (wt.comp pe)).pair
      (nat_add.comp (dst.comp pe) (nat_mul.comp pn (dst.comp snd)))))

lemma prRow : Primrec₂ fun x : Aut × Aut => fun p : ℕ × ℕ => row x.1 x.2 p.1 p.2 := by
  have pe : Primrec fun x : (Aut × Aut) × ℕ × ℕ => pick x.1.2 x.2.1 x.2.2 :=
    prPick.comp (snd.comp fst) snd
  have same : PrimrecRel fun t e : Edge => t.2.1 = e.2.1 :=
    Primrec.eq.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))
  have params : Primrec fun x : (Aut × Aut) × ℕ × ℕ =>
      (x.1.2.1, x.2.1, x.2.2, pick x.1.2 x.2.1 x.2.2) :=
    (fst.comp (snd.comp fst)).pair ((fst.comp snd).pair ((snd.comp snd).pair pe))
  apply Primrec₂.mk
  exact list_map (same.listFilter.comp (snd.comp (fst.comp fst)) pe)
    (prMake.comp (params.comp fst) snd).to₂

lemma prTable : Primrec₂ table := by
  have part : Primrec₂ fun x : Aut × Aut => fun b : ℕ =>
      (List.range x.2.2.length).flatMap fun z => row x.1 x.2 b z := by
    apply Primrec₂.mk
    exact list_flatMap (list_range.comp (list_length.comp (snd.comp (snd.comp fst))))
      (prRow.comp (fst.comp fst) ((snd.comp fst).pair snd)).to₂
  exact list_flatMap (list_range.comp (fst.comp snd)) part

lemma prProduct : Primrec₂ product :=
  (nat_mul.comp (fst.comp snd) (fst.comp fst)).pair (prTable.comp fst snd)

lemma mem_table {A B : Aut} {c : Edge} :
    c ∈ table A B ↔ ∃ b < B.1, ∃ z < B.2.length, ∃ t ∈ A.2,
      t.2.1 = (pick B b z).2.1 ∧ make B.1 b z (pick B b z) t = c := by
  simp only [table, row, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, decide_eq_true_eq, and_assoc]

lemma step (A B : Aut)
    (a b z : ℕ) (h : b < B.1) (hz : z < B.2.length) (q : ℕ) (u : ℚ) :
    (index B.1 a b, z, u, q) ∈ (product A B).2 ↔
      ∃ a' v, (a, (pick B b z).2.1, v, a') ∈ A.2 ∧
        q = index B.1 a' (pick B b z).2.2.2 ∧ u = v - (pick B b z).2.2.1 := by
  change (index B.1 a b, z, u, q) ∈ table A B ↔ _
  rw [mem_table]
  constructor
  · rintro ⟨j, hj, w, _, ⟨i, s, v, i'⟩, ht, hs, he⟩
    change (index B.1 i j, w, v - (pick B j w).2.2.1,
      index B.1 i' (pick B j w).2.2.2) = (index B.1 a b, z, u, q) at he
    simp only [Prod.mk.injEq] at he
    obtain ⟨hi, hw, hu, hq⟩ := he
    obtain ⟨hi', hj'⟩ := index_inj hj h hi
    subst i j w
    change s = (pick B b z).2.1 at hs
    subst s
    exact ⟨i', v, ht, hq.symm, hu.symm⟩
  · rintro ⟨i', v, ht, rfl, rfl⟩
    exact ⟨b, h, z, hz, _, ht, rfl, rfl⟩

lemma valid_product {k : ℕ} {A B : Aut} (ha : Valid k A) (hb : Valid k B) :
    Valid B.2.length (product A B) := by
  refine ⟨Nat.mul_pos hb.1 ha.1, ?_, ?_⟩
  · intro c hc
    obtain ⟨b, h, z, hz, t, ht, _, rfl⟩ := mem_table.mp hc
    have et := ha.2.1 t ht
    have ee := hb.2.1 _ (mem_out.mp (pick_mem hb h hz)).1
    exact ⟨index_lt et.1 h, hz, index_lt et.2.2 ee.2.2⟩
  · intro x hx z hz
    obtain ⟨a, h₁, b, h₂, rfl⟩ := index_surj (m := A.1) hb.1 hx
    have ee := hb.2.1 _ (mem_out.mp (pick_mem hb h₂ hz)).1
    obtain ⟨⟨i, j, v, i'⟩, ht, hi, hj⟩ := ha.2.2 a h₁ _ ee.2.1
    change i = a at hi
    change j = (pick B b z).2.1 at hj
    subst i j
    exact ⟨_, (step A B a b z h₂ hz _ _).mpr ⟨i', v, ht, rfl, rfl⟩, rfl, rfl⟩

section
open Classical

def good (x : Input) : Prop := Valid x.1 x.2.1 ∧ Valid x.1 x.2.2

lemma prGood : PrimrecPred good :=
  PrimrecPred.and (prValid.comp fst (fst.comp snd)) (prValid.comp fst (snd.comp snd))

noncomputable def build (x : Input) : ℕ × Aut :=
  if good x then (x.2.2.2.length, product x.2.1 x.2.2) else (0, 0, [])

lemma prBuild : Primrec build := by
  unfold build
  exact Primrec.ite prGood
    ((list_length.comp (snd.comp (snd.comp snd))).pair
      (prProduct.comp (fst.comp snd) (snd.comp snd))) (const (0, 0, []))

lemma valid_build (k : ℕ) (A B : Aut) :
    Valid (build (k, A, B)).1 (build (k, A, B)).2 ↔ Valid k A ∧ Valid k B := by
  by_cases h : good (k, A, B)
  · rw [build, if_pos h]
    exact ⟨fun _ => h, fun hh => valid_product hh.1 hh.2⟩
  · rw [build, if_neg h]
    exact ⟨fun bad => False.elim ((Nat.lt_irrefl 0) bad.1), fun hh => False.elim (h hh)⟩

lemma compilation : OMA.R_discounted_sum_automata_equivalence_R1.H1 := by
  refine ⟨build, prBuild.to_comp, ?_⟩
  intro k A B
  refine ⟨valid_build k A B, ?_⟩
  intro ha hb
  have hg : good (k, A, B) := ⟨ha, hb⟩
  have he : build (k, A, B) = (B.2.length, product A B) := by rw [build, if_pos hg]
  simp only [he]
  refine ⟨index B.1, fun b z => (pick B b z).2.1, fun b z => (pick B b z).2.2.1,
    fun b z => (pick B b z).2.2.2, ?_, ?_, ?_, ?_⟩
  · simp [index]
  · intro b h z hz
    obtain ⟨ht, hs⟩ := mem_out.mp (pick_mem hb h hz)
    have eqn : (b, (pick B b z).2.1, (pick B b z).2.2.1, (pick B b z).2.2.2) =
        pick B b z := Prod.ext hs.symm rfl
    rw [eqn]
    exact ht
  · intro b t u b' ht
    obtain ⟨z, hz, hez⟩ := pick_covers (B := B) ht
    change pick B b z = (b, t, u, b') at hez
    exact ⟨z, hz, by simp [hez], by simp [hez], by simp [hez]⟩
  · intro a _ b h z hz q u
    exact step A B a b z h hz q u

end
end DiscountTable

theorem OMA.solution : OMA.R_discounted_sum_automata_equivalence_R1.H1 := by
  exact DiscountTable.compilation
