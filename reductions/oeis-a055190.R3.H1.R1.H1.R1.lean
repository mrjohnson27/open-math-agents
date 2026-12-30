import OMAReductions.R_oeis_a055190_R3_H1_R1

-- Credit: @PythonProgrammer77
-- Source: https://oeis.org/A055190
-- Parent #414807, using @qtyan0721's reduction #375337.
namespace OMA.R_oeis_a055190_R3_H1_R1_H1_R1
open OMA.S_oeis_a055190
open OMA.R_oeis_a055190_R3_H1_R1 (support segment)
open OMA.R_oeis_a055190_R3 (support_mono)
open Finset

/-- Reading the segment through an arbitrary weight on labels. -/
lemma segmentCost (w : List ℕ) (g : ℕ → ℕ) :
    ((nextSeg w).map g).sum = ∑ x ∈ w.toFinset, (g (w.count x)+g x) := by
  have aux (l : List ℕ) :
      ((l.flatMap fun x => [w.count x,x]).map g).sum =
      (l.map fun x => g (w.count x)+g x).sum := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
        List.sum_cons,List.map_nil,List.sum_nil,add_zero,ih]
  unfold nextSeg
  rw [aux,← List.sum_toFinset _ (show w.reverse.dedup.reverse.Nodup by simp [List.nodup_dedup]),
    support]

lemma byValue (w : List ℕ) (g : ℕ → ℕ) :
    (w.map g).sum = ∑ x ∈ w.toFinset, w.count x * g x := by
  suffices ∀ s : Finset ℕ, w.toFinset ⊆ s →
      (w.map g).sum = ∑ x ∈ s, w.count x * g x from this _ (Subset.refl _)
  induction w with
  | nil => simp
  | cons a l ih =>
    intro s hs
    have ha : a ∈ s := hs (by simp)
    have h : l.toFinset ⊆ s := by intro x hx; exact hs (by simpa using Or.inr (List.mem_toFinset.mp hx) : x ∈ (a::l).toFinset)
    rw [List.map_cons,List.sum_cons,ih s h]
    simp [List.count_cons,add_mul,sum_add_distrib,ha,add_comm]

lemma remaining (t d : ℕ) (w : List ℕ) :
    (w.map fun x => if x ≤ t then x else d+1).sum =
    (w.map fun x => if x ≤ t then x else d).sum +
      ∑ x ∈ w.toFinset, (if x ≤ t then 0 else w.count x) := by
  rw [byValue,byValue,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : x ≤ t <;> simp [h,mul_add]

lemma atZero (l : List ℕ) (t : ℕ) :
    (l.map fun x => if x ≤ t then x else 0).sum =
      (l.filter fun x => decide (x ≤ t)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x≤t <;> simp [h,ih]

/-- Amortization at a single label. If the current count c is positive
and rises to e, the remaining contribution at this label is bounded
using the number of stages left and the distance of c to the cutoff. -/
lemma paid (t j x c e d : ℕ) (hj : d+j+1=t) (_hc : 0<c) (he : c<e) :
    (if c ≤ t then c else d) + x +
      (d*x + (j+2)*min d (t+1-e)) ≤
    (d+1)*x + (j+1)*min (d+1) (t+1-c) + d := by
  by_cases l : c≤t
  · rw [if_pos l]
    have h : min d (t+1-e)+1 ≤ min (d+1) (t+1-c) := by omega
    have u : min d (t+1-e)+c ≤ t := by omega
    linarith only [Nat.mul_le_mul_left (j+1) h,u,hj]
  · rw [if_neg l,show t+1-e=0 by omega]
    simp only [_root_.min_zero,mul_zero]
    nlinarith [Nat.zero_le ((j+1)*min (d+1) (t+1-c))]

lemma cap (t j x c : ℕ) (h : j≤t) :
    4*((t-j)*x+(j+1)*min (t-j) (t+1-c)) ≤ (t+x+1)^2 := by
  have v := Nat.mul_le_mul_left (j+1) (min_le_left (t-j) (t+1-c))
  generalize hd : t-j=d at *
  have e : t=d+j := by omega
  rw [e] at v ⊢
  have sq : 4*d*(x+j+1) ≤ (d+j+x+1)^2 := by
    zify
    nlinarith [sq_nonneg ((d:ℤ)-j-x-1)]
  linarith

lemma capSum (t : ℕ) : 2*(∑ x ∈ range (t+1), (t+x+1)^2) ≤ 5*(t+1)^3 := by
  have h : (∑ x ∈ range (t+1), (t+x+1)^2) ≤
      ∑ x ∈ range (t+1), ((t+1)^2+3*(t+1)*x) := by
    apply sum_le_sum
    intro x hx
    have := mem_range.mp hx
    nlinarith
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,← mul_sum] at h
  have e := sum_range_id_mul_two (t+1)
  rw [Nat.add_sub_cancel] at e
  nlinarith [congrArg (fun u : ℕ => 3*(t+1)*u) e]

lemma changePrice (t j d : ℕ) (eq : d+j+1=t)
    (P : ℕ → ℕ → ℕ)
    (form : ∀ k x, P k x = if (written k).count x=0 then (t+x+1)^2
      else 4*((t-k)*x+(k+1)*min (t-k) (t+1-(written k).count x))) :
    4*((written (j+1)).map fun x => if x≤t then x else d).sum +
        (∑ x ∈ range (t+1), P (j+1) x) ≤
    4*((written j).map fun x => if x≤t then x else d+1).sum +
        (∑ x ∈ range (t+1), P j x) + 4*d*(written j).toFinset.card := by
  let w := written j
  let S := w.toFinset
  let T := range (t+1)
  let A := S ∪ T
  let g := fun x => if x≤t then x else d
  let u := fun x => if x ∈ S then 4*(g (w.count x)+g x) else 0
  let v := fun x => if x ∈ S then 4*((if x≤t then 0 else w.count x)+d) else 0
  let R := fun k x => if x ∈ T then P k x else 0
  have h : (∑ x ∈ A, (u x + R (j+1) x)) ≤ ∑ x ∈ A, (v x + R j x) := by
    apply sum_le_sum
    intro x _
    by_cases hx : x ∈ S
    · have hc : 0<w.count x := List.count_pos_iff.mpr (List.mem_toFinset.mp hx)
      have he : w.count x < (written (j+1)).count x :=
        OMA.R_oeis_a055190_R3.count_rise (List.mem_toFinset.mp hx)
      by_cases hxt : x≤t
      · have ht : x ∈ T := mem_range.mpr (by omega)
        have hi : t-j=d+1 := by omega
        have hi' : t-(j+1)=d := by omega
        simp only [u,v,R,if_pos hx,if_pos ht,form,← show w=written j from rfl,
          if_neg (by omega : (written (j+1)).count x ≠ 0),if_neg hc.ne',
          g,if_pos hxt,hi,hi',zero_add]
        linarith only [paid t j x _ _ d eq hc he]
      · have ht : x ∉ T := by simpa [T] using hxt
        simp only [u,v,R,if_pos hx,if_neg ht,g,if_neg hxt]
        split <;> omega
    · by_cases hxt : x ∈ T
      · have h0 : (written j).count x=0 :=
          List.count_eq_zero.mpr (fun h => hx (List.mem_toFinset.mpr h))
        simp only [u,v,R,if_neg hx,if_pos hxt,form,h0,if_true,zero_add]
        split
        · exact le_rfl
        · exact cap t (j+1) _ _ (by omega)
      · simp [u,v,R,hx,hxt]
  have a : A.filter (fun x => x ∈ S) = S := by ext; simp [A]
  have b : A.filter (fun x => x ∈ T) = T := by ext; simp [A]
  simp only [u,v,R,sum_add_distrib,← sum_filter,a,b,← mul_sum] at h
  rw [sum_const,smul_eq_mul] at h
  rw [written,List.map_append,List.sum_append,segmentCost,remaining,sum_add_distrib]
  unfold S T g w at h
  linarith only [h]

/- A bound in terms of the lengths alone. The additive term is
at most 5/8 times the cube of t+1, plus the initial four. -/
set_option maxHeartbeats 900000 in
theorem sharp (t : ℕ) :
    8*((written t).filter fun x => decide (x ≤ t)).sum ≤
      32+4*(∑ i ∈ range t, (written i).length)+5*(t+1)^3 := by
  let P := fun j x => if (written j).count x=0 then (t+x+1)^2
    else 4*((t-j)*x+(j+1)*min (t-j) (t+1-(written j).count x))
  have go (j : ℕ) (hj : j ≤ t) :
      8*((written j).map fun x => if x≤t then x else t-j).sum +
        2*(∑ x ∈ range (t+1), P j x) ≤
      32+4*(∑ i ∈ range j, (written i).length)+5*(t+1)^3+
        4*(t-j)*(written j).length := by
    induction j with
    | zero =>
      have bound : ∑ x ∈ range (t+1), P 0 x ≤ ∑ x ∈ range (t+1), (t+x+1)^2 := by
        apply sum_le_sum
        intro x _
        unfold P
        split
        · exact le_rfl
        exact cap t 0 _ _ (by omega)
      have ic : ((written 0).map fun x => if x≤t then x else t-0).sum ≤ 4 := by
        simp [written];split <;> omega
      linarith only [ic,bound,capSum t,Nat.zero_le (4*(t-0)*(written 0).length),
        Nat.zero_le (∑ i ∈ range 0,(written i).length)]
    | succ j ih =>
      specialize ih (by omega)
      have h := changePrice t j (t-(j+1)) (by omega) P (by intros;rfl)
      rw [show t-j=t-(j+1)+1 by omega] at ih
      rw [sum_range_succ (fun i => (written i).length),show (written (j+1)).length=
        (written j).length+2*(written j).toFinset.card from by
          rw [written,List.length_append,(segment _).2]]
      linarith only [h,ih]
  have h := go t le_rfl
  rw [Nat.sub_self,atZero,mul_zero,zero_mul,add_zero] at h
  exact (Nat.le_add_right _ _).trans h

lemma lastLength (t : ℕ) :
    (written t).length ≤ 1+2*t*(written t).toFinset.card := by
  rw [OMA.R_oeis_a055190_R3_H1_R1.lengthExact]
  have h : (∑ i ∈ range t, (written i).toFinset.card) ≤
      ∑ _i ∈ range t, (written t).toFinset.card := by
    apply sum_le_sum
    intro i hi
    exact card_le_card (support_mono (mem_range.mp hi).le)
  rw [sum_const,card_range,smul_eq_mul] at h
  linarith

lemma convexLength (t : ℕ) :
    2*(∑ i ∈ range t, (written i).length) ≤ t*((written t).length+1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,written,List.length_append,(segment _).2]
    linarith only [ih,lastLength t]

/-- This alternative does not require a history estimate. In particular
the desired inequality is unconditional at every stage t ≥ 128 where
the length reaches 18t². -/
theorem longEnough (t : ℕ) (ht : 128 ≤ t) (h : 18*t^2 ≤ (written t).length) :
    7*((written t).filter fun x => decide (x ≤ t)).sum ≤ 2*t*(written t).length := by
  have e : 224+14*t+35*(t+1)^3 ≤ 36*t^3 := by
    have a := Nat.mul_le_mul_right t ht
    have b := Nat.mul_le_mul_right (t^2) ht
    linarith
  linarith only [e,sharp t,convexLength t,Nat.mul_le_mul_left t h]

/-- A base B expansion with one contribution per occurrence.
The remainder bound keeps the digit calculation independent of
the number of distinct labels. -/
lemma splitCode (B i : ℕ) (hb : 1 < B) (w : List ℕ) :
    ∃ r q : ℕ, B*r ≤ w.length * B^i ∧
      (w.map (fun x => B^x)).sum = r+B^i*(w.count i+B*q) := by
  induction w with
  | nil => exact ⟨0,0,by simp,by simp⟩
  | cons x w ih =>
    obtain ⟨r,q,h,e⟩ := ih
    rw [List.map_cons,List.sum_cons,List.length_cons,List.count_cons,e]
    rcases lt_trichotomy x i with lt|eq|gt
    · refine ⟨r+B^x,q,?_,?_⟩
      · have := Nat.pow_le_pow_right (by omega : 0<B) (show x+1 ≤ i by omega)
        rw [pow_succ] at this
        linarith
      simp [lt.ne]
      ring
    · subst x
      refine ⟨r,q,h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_⟩
      simp
      ring
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show i+1≤x by omega)
      refine ⟨r,q+B^k,h.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),?_⟩
      simp only [beq_iff_eq,if_neg (by omega : i+1+k≠i),add_zero,pow_add,pow_one]
      ring

lemma readCode (B i : ℕ) (hb : 1<B) (w : List ℕ) (hw : w.length<B) :
    ((w.map fun x => B^x).sum / B^i) % B = w.count i := by
  obtain ⟨r,q,h,e⟩ := splitCode B i hb w
  have hp : 0<B^i := pow_pos (by omega) i
  have lt : r<B^i := lt_of_mul_lt_mul_left
    (h.trans_lt (Nat.mul_lt_mul_of_pos_right hw hp)) (Nat.zero_le _)
  rw [e,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt lt,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (List.count_le_length.trans_lt hw)]

lemma supportCode (B m : ℕ) (hb : 1<B) (w : List ℕ)
    (hw : (w.map fun x => B^x).sum < B^m) : w.toFinset ⊆ range m := by
  intro i hi
  apply mem_range.mpr
  have h : B^i ≤ (w.map fun x => B^x).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩)
  by_contra! hn
  exact hw.not_ge ((Nat.pow_le_pow_right (by omega : 0<B) hn).trans h)

lemma scanSum (f : ℕ → ℕ) (n : ℕ) :
    Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => a + f i) n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,← ih]

lemma reportedCode (m : ℕ) (w : List ℕ) (g v : ℕ → ℕ)
    (hv : ∀ i, v i = w.count i) (h : w.toFinset ⊆ range m) :
    (∑ i ∈ range m, if v i = 0 then 0 else g i + g (v i)) =
        ((nextSeg w).map g).sum ∧
    (∑ i ∈ range m, if v i = 0 then 0 else 2) = (nextSeg w).length := by
  have sub (f : ℕ → ℕ) :
      (∑ i ∈ range m, if v i = 0 then 0 else f i) = ∑ i ∈ w.toFinset, f i := by
    symm
    calc
      _ = ∑ i ∈ w.toFinset, if v i = 0 then 0 else f i := by
        apply sum_congr rfl
        intro i hi
        simp [hv,List.count_eq_zero,List.mem_toFinset.mp hi]
      _ = _ := sum_subset h (by
        intro i _ hi
        simp [hv,List.count_eq_zero,show i ∉ w by simpa using hi])
  rw [sub (fun i => g i + g (v i)),sub (fun _ => 2),segmentCost,(segment _).2]
  exact ⟨sum_congr rfl (fun i _ => by rw [hv,add_comm]),by simp [mul_comm]⟩

lemma truncatedCode (t : ℕ) (w : List ℕ) (v : ℕ → ℕ) (hv : ∀ i, v i=w.count i) :
    (∑ i ∈ range (t+1), i*v i) = (w.filter fun x => decide (x≤t)).sum := by
  rw [← atZero,byValue]
  have eq (s : Finset ℕ) :
      (∑ x ∈ s, w.count x * (if x≤t then x else 0)) =
      ∑ x ∈ s.filter (fun i => i≤t), x*v x := by
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : i≤t <;> simp [h,hv,mul_comm]
  rw [eq]
  symm
  apply sum_subset
  · intro i hi; exact mem_range.mpr (by have := (mem_filter.mp hi).2;omega)
  intro i hi hn
  have h : i∉w := by
    intro c
    exact hn (mem_filter.mpr ⟨List.mem_toFinset.mpr c,by have := mem_range.mp hi;omega⟩)
  simp [hv,List.count_eq_zero_of_not_mem h]

set_option maxHeartbeats 500000 in
lemma simulate (t K : ℕ) (lo : 64 ≤ t) (hi : t < K) (limit : ℕ → ℕ)
    (code : ℕ → ℕ) (digit : ℕ → ℕ → ℕ) (row : ℕ → ℕ × ℕ)
    (cp : code = fun i => 16777216^i)
    (dp : ∀ c i, digit c i = (c / 16777216^i)%16777216)
    (zero : row 0 = (code 4,1))
    (advance : ∀ k, row (k+1) =
      ((row k).1 + Nat.rec (motive:=fun _ => ℕ) 0
        (fun i a => a + (if digit (row k).1 i = 0 then 0 else code i + code (digit (row k).1 i))) (limit k),
       (row k).2 + Nat.rec (motive:=fun _ => ℕ) 0
        (fun i a => a + (if digit (row k).1 i = 0 then 0 else 2)) (limit k)))
    (facts : ∀ k : Fin K, let r:=row k.val
      r.1 < code (limit k.val) ∧ r.2 < 16777216 ∧ (64 ≤ k.val →
        7 * Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => a + i * digit r.1 i) (k.val+1) ≤
          2 * k.val * r.2)) :
    7*((written t).filter fun x => decide (x ≤ t)).sum ≤ 2*t*(written t).length := by
  let update (c i : ℕ) := if digit c i = 0 then 0 else code i + code (digit c i)
  let width (c i : ℕ) := if digit c i = 0 then 0 else 2
  have read (w : List ℕ) (c : ℕ) (hc : c=(w.map code).sum) (hw : w.length<16777216) :
      ∀ i, digit c i = w.count i := by
    intro i
    rw [dp,hc,cp]
    exact readCode 16777216 i (by decide) w hw
  have sim (k : ℕ) (hk : k<K) :
      (row k).1=((written k).map code).sum ∧ (row k).2=(written k).length := by
    induction k with
    | zero => simp [zero,written]
    | succ k ih =>
      obtain ⟨ic,il⟩ := ih (by omega)
      have f := facts ⟨k,by omega⟩
      change (row k).1 < code (limit k) ∧ (row k).2<16777216 ∧ _ at f
      have hw : (written k).length<16777216 := il ▸ f.2.1
      have sub : (written k).toFinset ⊆ range (limit k) := by
        have h := f.1
        rw [ic,cp] at h
        exact supportCode 16777216 _ (by decide) _ h
      have h := reportedCode _ _ code _ (read _ _ ic hw) sub
      rw [advance]
      change (row k).1 + Nat.rec (motive:=fun _ => ℕ) 0
          (fun i a => a + update (row k).1 i) (limit k) = _ ∧
        (row k).2 + Nat.rec (motive:=fun _ => ℕ) 0
          (fun i a => a + width (row k).1 i) (limit k) = _
      rw [written,List.map_append,List.sum_append,List.length_append]
      exact ⟨congrArg₂ Nat.add ic ((scanSum (update (row k).1) (limit k)).trans h.1),
        congrArg₂ Nat.add il ((scanSum (width (row k).1) (limit k)).trans h.2)⟩
  obtain ⟨ic,il⟩ := sim t hi
  have q := facts ⟨t,hi⟩
  have hw : (written t).length < 16777216 := by rw [← il]; exact q.2.1
  have p := q.2.2 lo
  change 7 * Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => a + i * digit (row t).1 i) (t+1) ≤
    2 * t * (row t).2 at p
  have e := (scanSum (fun i => i * digit (row t).1 i) (t+1)).trans
    (truncatedCode t _ _ (read _ _ ic hw))
  exact (congrArg (fun k : ℕ => 7*k) e).symm.le.trans
    (p.trans (congrArg (fun k : ℕ => 2*t*k) il).le)

/- Kernel computation of the histogram and the length. No table of
sequence values or external certificate is used. The histogram
uses lanes of 24 bits. The two bounds in facts check that no carry
or truncation can interfere with the inductive simulation. -/
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 10000 in
theorem initial (t : ℕ) (lo : 64 ≤ t) (hi : t < 257) :
    7*((written t).filter fun x => decide (x ≤ t)).sum ≤ 2*t*(written t).length := by
  let digit (c i : ℕ) := (c >>> (24*i)) % 16777216
  let limit (t : ℕ) := t*t/64+4*t+10
  let code (x : ℕ) := 1 <<< (24*x)
  let update (c i : ℕ) := if digit c i = 0 then 0 else code i + code (digit c i)
  let width (c i : ℕ) := if digit c i = 0 then 0 else 2
  let row (t : ℕ) := Nat.rec (motive:=fun _ => ℕ × ℕ) (code 4,1) (fun j v =>
    (v.1 + Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => a + update v.1 i) (limit j),
     v.2 + Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => a + width v.1 i) (limit j))) t
  have facts : ∀ t : Fin 257, let r:=row t.val
         r.1 < code (limit t.val) ∧ r.2 < 16777216 ∧ (64 ≤ t.val →
           7 * Nat.rec (motive:=fun _ => ℕ) 0 (fun i a => a + i * digit r.1 i) (t.val+1) ≤
            2 * t.val * r.2) := by
    unfold row width update code digit limit
    decide +kernel
  apply simulate t 257 lo hi limit code digit row _ _ rfl (fun _ => rfl) facts
  · funext i
    simp only [code,Nat.shiftLeft_eq,one_mul,pow_mul]
    rfl
  · intro c i
    simp only [digit,Nat.shiftRight_eq_div_pow,pow_mul]
    rfl

/-- A lower bound for the number of entries. -/
def H1 : Prop :=
  ∀ t : ℕ, 257 ≤ t → 5*t^2 ≤ (written t).length

/-- An upper bound for the time average relative to the endpoint.
This involves only list lengths and no weighted sums of labels. -/
def H2 : Prop :=
  ∀ t : ℕ, 257 ≤ t →
    100*(∑ i ∈ range t, (written i).length) ≤ 31*t*(written t).length

lemma tailBound (h1 : H1) (h2 : H2) (t : ℕ) (ht : 257≤t) :
    7*((written t).filter fun x => decide (x ≤ t)).sum ≤ 2*t*(written t).length := by
  have p : 100*(32+5*(t+1)^3) ≤ 510*t^3 := by
    have u := Nat.mul_le_mul_right t ht
    have v := Nat.mul_le_mul_right (t^2) ht
    linarith
  linarith only [sharp t,p,h2 t ht,Nat.mul_le_mul_left t (h1 t ht),Nat.zero_le (t^3)]

theorem main : H1 → H2 → OMA.R_oeis_a055190_R3_H1_R1.H1 := by
  intro h1 h2 t ht
  rcases lt_or_ge t 257 with h|h
  · exact initial t ht h
  · exact tailBound h1 h2 t h

end OMA.R_oeis_a055190_R3_H1_R1_H1_R1
