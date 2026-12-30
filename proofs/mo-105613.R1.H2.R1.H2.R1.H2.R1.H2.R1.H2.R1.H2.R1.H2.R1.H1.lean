import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @Qwert-ly

section
open Classical OMA.S_mo_105613

namespace CardForest105613

private abbrev K := ℕ × ℕ
private abbrev Side := K ⊕ K
private abbrev RelN (n : ℕ) := Fin n → Fin n → Prop
variable {n : ℕ} {A B R : RelN n}
private abbrev Away (a : Fin n) := {x : Fin n // x ≠ a}

private noncomputable def tick (P : Prop) : ℕ := if P then 1 else 0

private lemma tick_congr {P Q : Prop} (h : P ↔ Q) : tick P = tick Q :=
  congrArg tick (propext h)

private lemma tick_iff {P Q : Prop} (h : tick P = tick Q) : P ↔ Q := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [tick, hp, hq] at *

private lemma sum_tick {X : Type} [Fintype X] (P : X → Prop) :
    (∑ x, tick (P x)) = Nat.card {x // P x} := by
  unfold tick
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype, Nat.cast_id]

private noncomputable def count {X Y : Type} [Fintype X] (f : X → Y) (k : Y) :=
  ∑ x, tick (f x = k)

private lemma match_counts {X Y T : Type} [Fintype X] [Fintype Y]
    (f : X → T) (g : Y → T) (h : ∀ k, count f k = count g k) :
    ∃ e : X ≃ Y, ∀ x, g (e x) = f x := by
  have hc (k : T) : Fintype.card {x // f x = k} = Fintype.card {y // g y = k} := by
    have hk := h k
    unfold count at hk
    rw [sum_tick, sum_tick, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hk
    exact hk
  let E (k : T) : {x // f x = k} ≃ {y // g y = k} := Fintype.equivOfCardEq (hc k)
  exact ⟨Equiv.ofFiberEquiv E, Equiv.ofFiberEquiv_map E⟩

private noncomputable def P (R : RelN n) (x : Fin n) : K :=
  (Nat.card {u // R u x}, Nat.card {u // R x u})

private noncomputable def Q (R : RelN n) (a x : Fin n) : K :=
  (Nat.card {u // u ≠ a ∧ R u x}, Nat.card {u // u ≠ a ∧ R x u})

private lemma sum_away (a : Fin n) (F : Fin n → Prop) :
    (∑ u : Away a, tick (F u.val)) = Nat.card {u // u ≠ a ∧ F u} := by
  rw [sum_tick]
  exact Nat.card_congr {
    toFun := fun u => ⟨u.val.val, u.val.property, u.property⟩
    invFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

private lemma split_count (a : Fin n) (F : Fin n → Prop) :
    Nat.card {u // F u} = Nat.card {u // u ≠ a ∧ F u} + tick (F a) := by
  rw [← sum_tick F, Fintype.sum_eq_add_sum_subtype_ne _ a, sum_away a F, add_comm]

private lemma pin (R : RelN n) (a x : Fin n) :
    (P R x).1 = (Q R a x).1 + tick (R a x) :=
  split_count a (fun u => R u x)

private lemma pout (R : RelN n) (a x : Fin n) :
    (P R x).2 = (Q R a x).2 + tick (R x a) :=
  split_count a (R x)

private lemma self_q (w : WellFounded R) (x : Fin n) : Q R x x = P R x := by
  apply Prod.ext
  · simpa [tick, w.irrefl.irrefl x] using (pin R x x).symm
  · simpa [tick, w.irrefl.irrefl x] using (pout R x x).symm

private lemma card_q {a b : Fin n} (e : Away a ≃ Away b)
    (he : ∀ x y, deleteVertex A a x y ↔ deleteVertex B b (e x) (e y)) (x : Away a) :
    Q A a x.val = Q B b (e x).val := by
  apply Prod.ext
  · change Nat.card {u // u ≠ a ∧ A u x.val} = Nat.card {u // u ≠ b ∧ B u (e x).val}
    rw [← sum_away a (fun u => A u x.val), ← sum_away b (fun u => B u (e x).val)]
    exact Fintype.sum_equiv e _ _ (fun y => tick_congr (he y x))
  · change Nat.card {u // u ≠ a ∧ A x.val u} = Nat.card {u // u ≠ b ∧ B (e x).val u}
    rw [← sum_away a (A x.val), ← sum_away b (B (e x).val)]
    exact Fintype.sum_equiv e _ _ (fun y => tick_congr (he x y))

private noncomputable def hist (R : RelN n) (i j : ℕ) := count (P R) (i,j)

-- Predecessors of the lowest rank and successors of the highest rank
-- are disjoint and lie entirely outside the fibre.
private lemma hist_bound (w : WellFounded R) (i j : ℕ) :
    hist R i j ≤ n - (i + j) := by
  let : IsWellFounded (Fin n) R := ⟨w⟩
  let r := IsWellFounded.rank R
  have inc {x y : Fin n} (h : R x y) : r x < r y := IsWellFounded.rank_lt_of_rel h
  let S := Finset.univ.filter (fun x => P R x = (i,j))
  by_cases hs : S.Nonempty
  · obtain ⟨a, ha, low⟩ := Finset.exists_min_image S r hs
    obtain ⟨b, hb, high⟩ := Finset.exists_max_image S r hs
    have ab := low b hb
    have point (x : Fin n) :
        tick (P R x = (i,j)) + tick (R x a) + tick (R b x) ≤ 1 := by
      by_cases hx : P R x = (i,j)
      · have mem : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
        have h₁ : ¬ R x a := fun h => (inc h).not_ge (low x mem)
        have h₂ : ¬ R b x := fun h => (inc h).not_ge (high x mem)
        simp [tick, hx, h₁, h₂]
      · by_cases h : R x a
        · have h₂ : ¬ R b x := fun h' => (lt_trans (inc h') (inc h)).not_ge ab
          simp [tick, hx, h, h₂]
        · by_cases h' : R b x <;> simp [tick, hx, h, h']
    have bound := Finset.sum_le_sum (s := Finset.univ) (fun x _ => point x)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_tick (fun x => R x a),
      sum_tick (R b), Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at bound
    change hist R i j + (P R a).1 + (P R b).2 ≤ n at bound
    rw [(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2] at bound
    change hist R i j + i + j ≤ n at bound
    omega
  · have hz : hist R i j = 0 := by
      unfold hist count
      apply Finset.sum_eq_zero
      intro x hx
      have h : P R x ≠ (i,j) := fun he => hs ⟨x, Finset.mem_filter.mpr ⟨hx, he⟩⟩
      simp [tick, h]
    rw [hz]
    exact Nat.zero_le _

-- Include the deleted vertex temporarily, with its unchanged pair.
private lemma local_balance (w : WellFounded R) (v x : Fin n) (i j : ℕ) :
    tick (Q R v x = (i,j)) +
        (tick (R v x) + tick (R x v)) * tick (P R x = (i,j)) =
      tick (P R x = (i,j)) + tick (R v x) * tick (P R x = (i+1,j)) +
        tick (R x v) * tick (P R x = (i,j+1)) := by
  have hp : P R x = ((Q R v x).1 + tick (R v x), (Q R v x).2 + tick (R x v)) :=
    Prod.ext (pin R v x) (pout R v x)
  rw [hp]
  generalize Q R v x = k
  obtain ⟨u,t⟩ := k
  by_cases h : R v x
  · have h' : ¬ R x v := w.asymmetric v x h
    simp [tick, h, h', add_comm]
  · by_cases h' : R x v <;> simp [tick, h, h', add_comm]

private lemma scale_tick (k l : K) (f : K → ℕ) :
    f k * tick (k = l) = f l * tick (k = l) := by
  by_cases h : k = l <;> simp [tick, h]

private lemma vertex_balance (w : WellFounded R) (x : Fin n) (i j : ℕ) :
    (∑ v, tick (Q R v x = (i,j))) + (i+j) * tick (P R x = (i,j)) =
      n * tick (P R x = (i,j)) + (i+1) * tick (P R x = (i+1,j)) +
        (j+1) * tick (P R x = (i,j+1)) := by
  have h := congrArg (fun f : Fin n → ℕ => ∑ v, f v)
    (funext (fun v => local_balance w v x i j))
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [sum_tick (fun v => R v x), sum_tick (R x)] at h
  rw [← scale_tick (P R x) (i,j) (fun k => k.1 + k.2),
    ← scale_tick (P R x) (i+1,j) Prod.fst, ← scale_tick (P R x) (i,j+1) Prod.snd]
  exact h

private noncomputable def cards (R : RelN n) (i j : ℕ) :=
  ∑ v : Fin n, ∑ x : Away v, tick (Q R v x.val = (i,j))

private lemma cards_eq (hd : HaveSameDeck A B) (i j : ℕ) : cards A i j = cards B i j := by
  obtain ⟨f,hf⟩ := hd
  unfold cards
  refine Fintype.sum_equiv f _ _ (fun v => ?_)
  obtain ⟨e,he⟩ := hf v
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  rw [card_q e he x]

private lemma recurrence (w : WellFounded R) (i j : ℕ) (hij : i+j+1 ≤ n) :
    cards R i j = (n - (i+j+1)) * hist R i j +
      (i+1) * hist R (i+1) j + (j+1) * hist R i (j+1) := by
  have row (v : Fin n) : (∑ x, tick (Q R v x = (i,j))) =
      tick (P R v = (i,j)) + ∑ x : Away v, tick (Q R v x.val = (i,j)) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ v, self_q w v]
  have h := congrArg (fun f : Fin n → ℕ => ∑ x, f x)
    (funext (fun x => vertex_balance w x i j))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simp only [row, Finset.sum_add_distrib] at h
  change hist R i j + cards R i j + (i+j) * hist R i j =
    n * hist R i j + (i+1) * hist R (i+1) j + (j+1) * hist R i (j+1) at h
  have hs : n * hist R i j =
      (n - (i+j+1)) * hist R i j + (i+j) * hist R i j + hist R i j := by
    have he := congrArg (fun t => t * hist R i j) (Nat.sub_add_cancel hij)
    calc n * hist R i j
        = ((n - (i+j+1)) + (i+j+1)) * hist R i j := he.symm
      _ = (n - (i+j+1)) * hist R i j + (i+j+1) * hist R i j := add_mul _ _ _
      _ = (n - (i+j+1)) * hist R i j +
            ((i+j) * hist R i j + 1 * hist R i j) := by rw [add_mul (i+j) 1]
      _ = (n - (i+j+1)) * hist R i j + (i+j) * hist R i j + hist R i j := by
            rw [one_mul, ← add_assoc]
  omega

private lemma balance (wa : WellFounded A) (wb : WellFounded B) (hd : HaveSameDeck A B)
    (i j : ℕ) (h : i+j+2 = n) :
    hist A i j + (i+1) * hist A (i+1) j + (j+1) * hist A i (j+1) =
    hist B i j + (i+1) * hist B (i+1) j + (j+1) * hist B i (j+1) := by
  have eq := cards_eq hd i j
  rw [recurrence wa i j (by omega), recurrence wb i j (by omega),
    show n - (i+j+1) = 1 by omega, one_mul, one_mul] at eq
  exact eq

private lemma dominant {u v a b c d m l : ℕ} (ha : a ≤ 2) (hb : b ≤ 2)
    (hc : c ≤ 1) (hd : d ≤ 1) (hl : m+2 < l)
    (eq : a + m*c + l*u = b + m*d + l*v) : u = v := by
  have c' : m*c ≤ m := by simpa using Nat.mul_le_mul_left m hc
  have d' : m*d ≤ m := by simpa using Nat.mul_le_mul_left m hd
  rcases lt_trichotomy u v with h|h|h
  · have hh := Nat.mul_le_mul_left l (show u+1 ≤ v from h)
    rw [Nat.mul_succ] at hh
    omega
  · exact h
  · have hh := Nat.mul_le_mul_left l (show v+1 ≤ u from h)
    rw [Nat.mul_succ] at hh
    omega

-- At the top of the triangle the recurrence has zero diagonal.
-- Start with the first three positions, then propagate from the left.
private lemma top_row (hn : 9 ≤ n) (wa : WellFounded A) (wb : WellFounded B)
    (hd : HaveSameDeck A B) (i j : ℕ) (h : i+j+1 = n) : hist A i j = hist B i j := by
  have start (u v : ℕ) (hs : u+v+1 = n) (hu : u ≤ 2) : hist A u v = hist B u v := by
    obtain _|v := v
    · omega
    have hh := balance wa wb hd u v (by omega)
    exact dominant (m := u+1) (l := v+1) ((hist_bound wa u v).trans (by omega))
      ((hist_bound wb u v).trans (by omega))
      ((hist_bound wa (u+1) v).trans (by omega))
      ((hist_bound wb (u+1) v).trans (by omega)) (by omega) hh
  induction i generalizing j with
  | zero => exact start _ _ h (by omega)
  | succ i ih =>
    by_cases small : i+1 ≤ 2
    · exact start _ _ h small
    have hh := balance wa wb hd i j (by omega)
    rw [ih (j+1) (by omega)] at hh
    have hc := Nat.add_right_cancel hh
    have ha := hist_bound wa i j
    have hb := hist_bound wb i j
    rcases lt_trichotomy (hist A (i+1) j) (hist B (i+1) j) with lt|eq|gt
    · have hm := Nat.mul_le_mul_left (i+1)
        (show hist A (i+1) j + 1 ≤ hist B (i+1) j from lt)
      rw [Nat.mul_succ] at hm
      omega
    · exact eq
    · have hm := Nat.mul_le_mul_left (i+1)
        (show hist B (i+1) j + 1 ≤ hist A (i+1) j from gt)
      rw [Nat.mul_succ] at hm
      omega

private lemma hist_eq (hn : 9 ≤ n) (wa : WellFounded A) (wb : WellFounded B)
    (hd : HaveSameDeck A B) (i j : ℕ) : hist A i j = hist B i j := by
  by_cases h : i+j < n
  · suffices ∀ d u v : ℕ, u+v+1+d = n → hist A u v = hist B u v from
      this (n-(i+j+1)) i j (by omega)
    intro d
    induction d with
    | zero => intro u v huv; exact top_row hn wa wb hd u v (by omega)
    | succ d ih =>
      intro u v huv
      have eq := cards_eq hd u v
      rw [recurrence wa u v (by omega), recurrence wb u v (by omega),
        ih (u+1) v (by omega), ih u (v+1) (by omega)] at eq
      exact Nat.eq_of_mul_eq_mul_left (show 0 < n - (u+v+1) by omega)
        (Nat.add_right_cancel (Nat.add_right_cancel eq))
  · have ha := hist_bound wa i j
    have hb := hist_bound wb i j
    omega

private lemma degree_match (hn : 9 ≤ n) (wa : WellFounded A) (wb : WellFounded B)
    (hd : HaveSameDeck A B) : ∃ e : Equiv.Perm (Fin n), ∀ x, P B (e x) = P A x := by
  apply match_counts (P A) (P B)
  rintro ⟨i,j⟩
  exact hist_eq hn wa wb hd i j

private lemma edge_split (w : WellFounded R) (a : Fin n) :
    (∑ x, (P R x).1) = (P R a).1 + (∑ x : Away a, (Q R a x.val).1) + (P R a).2 := by
  have h := congrArg (fun f : Fin n → ℕ => ∑ x, f x)
    (funext (fun x => pin R a x))
  simp only [Finset.sum_add_distrib] at h
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun x => (Q R a x).1) a, self_q w a,
    sum_tick (R a)] at h
  exact h

private lemma center_pair (wa : WellFounded A) (wb : WellFounded B)
    (f : Equiv.Perm (Fin n)) (hf : ∀ x, P B (f x) = P A x)
    {a b : Fin n} (e : Away a ≃ Away b) (hq : ∀ x : Away a, Q A a x.val = Q B b (e x).val)
    (unique : ∀ x, (P A x).1 + (P A x).2 = (P A a).1 + (P A a).2 → P A x = P A a) :
    P B b = P A a := by
  have whole : (∑ x, (P A x).1) = ∑ x, (P B x).1 :=
    Fintype.sum_equiv f _ _ (fun x => congrArg Prod.fst (hf x).symm)
  have part : (∑ x : Away a, (Q A a x.val).1) = ∑ x : Away b, (Q B b x.val).1 :=
    Fintype.sum_equiv e _ _ (fun x => congrArg Prod.fst (hq x))
  rw [edge_split wa a, edge_split wb b, part] at whole
  obtain ⟨y,hy⟩ := f.surjective b
  have hp : P B b = P A y := by rw [← hy, hf]
  exact hp.trans (unique y (by rw [← hp]; omega))

-- A cut potential for an arbitrary ordered pair of endpoints.
-- If the chosen edge is absent, the difference vanishes on every edge.
private lemma cut (G : SimpleGraph Side) (forest : G.IsAcyclic) (k l : K) :
    ∃ c : Side → ℕ, ∀ u v : K, G.Adj (.inl u) (.inr v) →
      c (.inl u) = c (.inr v) + tick ((u,v) = (k,l)) := by
  let a : Side := .inl k
  let b : Side := .inr l
  let H := G.deleteEdges {s(a,b)}
  refine ⟨fun z => tick (H.Reachable a z), ?_⟩
  intro u v h
  by_cases he : (u,v) = (k,l)
  · obtain ⟨hu,hv⟩ := Prod.mk.inj he
    subst u
    subst v
    have hr : H.Reachable a a := SimpleGraph.Reachable.refl _
    have hn : ¬ H.Reachable a b := SimpleGraph.isBridge_iff.mp
      (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp forest h)
    change tick (H.Reachable a a) = tick (H.Reachable a b) + tick ((k,l) = (k,l))
    simp [tick, hn]
  · have hn : s((Sum.inl u : Side), Sum.inr v) ∉ ({s(a,b)} : Set (Sym2 Side)) := by
      intro hm
      change s((Sum.inl u : Side), Sum.inr v) = s((Sum.inl k : Side), Sum.inr l) at hm
      rcases Sym2.eq_iff.mp hm with h₁|h₂
      · exact he (Prod.ext (Sum.inl.inj h₁.1) (Sum.inr.inj h₁.2))
      · cases h₂.1
    have hadj : H.Adj (.inl u) (.inr v) := SimpleGraph.deleteEdges_adj.mpr ⟨h,hn⟩
    rw [show tick ((u,v) = (k,l)) = 0 by simp [tick, he], add_zero]
    exact tick_congr ⟨fun r => r.trans hadj.reachable, fun r => r.trans hadj.symm.reachable⟩

private lemma transport {X : Type} [Fintype X] (G : SimpleGraph Side) (forest : G.IsAcyclic)
    (q f g : X → K) (hf : ∀ x, G.Adj (.inl (q x)) (.inr (f x)))
    (hg : ∀ x, G.Adj (.inl (q x)) (.inr (g x)))
    (margin : ∀ w : K → ℕ, (∑ x, w (f x)) = ∑ x, w (g x)) :
    ∃ e : Equiv.Perm X, ∀ x, q (e x) = q x ∧ g (e x) = f x := by
  have eq : ∀ t, count (fun x => (q x,f x)) t = count (fun x => (q x,g x)) t := by
    rintro ⟨k,l⟩
    obtain ⟨c,hc⟩ := cut G forest k l
    have flow (p : X → K) (hp : ∀ x, G.Adj (.inl (q x)) (.inr (p x))) :
        (∑ x, c (.inl (q x))) =
          (∑ x, c (.inr (p x))) + count (fun x => (q x,p x)) (k,l) := by
      unfold count
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun x _ => hc _ _ (hp x))
    have h := (flow f hf).symm.trans (flow g hg)
    have hm : (∑ x, c (.inr (f x))) = ∑ x, c (.inr (g x)) := margin (fun k => c (.inr k))
    rw [hm] at h
    exact Nat.add_left_cancel h
  obtain ⟨e,he⟩ := match_counts (fun x => (q x,f x)) (fun x => (q x,g x)) eq
  exact ⟨e, fun x => Prod.mk.inj (he x)⟩

-- Keep every homogeneous fibre fixed. In a mixed fibre even two
-- vertices of equal type are twins via a vertex of a different type.
private lemma adjust {X : Type} [Fintype X] (D : X → X → Prop) (q f g : X → K)
    (tw : ∀ x y, q x = q y → f x ≠ f y → ∀ z, (D x z ↔ D y z) ∧ (D z x ↔ D z y))
    (e : Equiv.Perm X) (he : ∀ x, q (e x) = q x ∧ g (e x) = f x) :
    ∃ d : Equiv.Perm X, (∀ x, q (d x) = q x ∧ g (d x) = f x) ∧
      ∀ x y, D x y ↔ D (d x) (d y) := by
  let mixed (k : K) := ∃ u v, q u = k ∧ q v = k ∧ f u ≠ f v
  let d (x : X) := if mixed (q x) then e x else x
  have dq (x : X) : q (d x) = q x := by
    unfold d
    split
    · exact (he x).1
    · rfl
  have inj : Function.Injective d := by
    intro x y h
    have eq := (dq x).symm.trans ((congrArg q h).trans (dq y))
    unfold d at h
    rw [eq] at h
    by_cases m : mixed (q y)
    · apply e.injective
      simpa only [if_pos m] using h
    · simpa only [if_neg m] using h
  have dg (x : X) : g (d x) = f x := by
    unfold d
    split
    · exact (he x).2
    · rename_i hn
      obtain ⟨y,hy⟩ := e.surjective x
      have ha := he y
      rw [hy] at ha
      exact ha.2.trans (by
        by_contra h
        exact hn ⟨y,x,ha.1.symm,rfl,h⟩)
  have twins (x z : X) : (D x z ↔ D (d x) z) ∧ (D z x ↔ D z (d x)) := by
    by_cases h : f x = f (d x)
    · by_cases m : mixed (q x)
      · obtain ⟨u,v,hu,hv,ne⟩ := m
        have witness : ∃ y, q y = q x ∧ f x ≠ f y := by
          by_cases hu' : f x = f u
          · exact ⟨v,hv,fun h' => ne (hu'.symm.trans h')⟩
          · exact ⟨u,hu,hu'⟩
        obtain ⟨y,hy,ny⟩ := witness
        have h₁ := tw x y hy.symm ny z
        have h₂ := tw (d x) y ((dq x).trans hy.symm) (by rw [← h]; exact ny) z
        exact ⟨h₁.1.trans h₂.1.symm, h₁.2.trans h₂.2.symm⟩
      · simp [d, m]
    · exact tw x (d x) (dq x).symm h z
  exact ⟨Equiv.ofBijective d ⟨inj, Finite.surjective_of_injective inj⟩,
    fun x => ⟨dq x, dg x⟩, fun x y => (twins x y).1.trans (twins y (d x)).2⟩

private def allowed (k l : K) : Prop :=
  l = k ∨ l = (k.1+1,k.2) ∨ l = (k.1,k.2+1)

private lemma step_pair (w : WellFounded R) (a x : Fin n) : allowed (Q R a x) (P R x) := by
  have hp : P R x = ((Q R a x).1 + tick (R a x), (Q R a x).2 + tick (R x a)) :=
    Prod.ext (pin R a x) (pout R a x)
  by_cases h : R a x
  · exact Or.inr (Or.inl (by simpa [tick, h, w.asymmetric a x h] using hp))
  · by_cases h' : R x a
    · exact Or.inr (Or.inr (by simpa [tick, h, h'] using hp))
    · exact Or.inl (by simpa [tick, h, h'] using hp)

private def graph (A : RelN n) (a : Fin n) : SimpleGraph Side :=
  SimpleGraph.fromRel (fun (u v : Side) => match u,v with
    | .inl k,.inr l => (∃ x, x ≠ a ∧ Q A a x = k) ∧ (∃ y, P A y = l) ∧ allowed k l
    | _,_ => False)

private lemma edge {a : Fin n} (x : Away a) (l : K) (hl : ∃ y, P A y = l)
    (h : allowed (Q A a x.val) l) :
    (graph A a).Adj (.inl (Q A a x.val)) (.inr l) := by
  unfold graph
  rw [SimpleGraph.fromRel_adj]
  exact ⟨by simp, Or.inl ⟨⟨x.val,x.property,rfl⟩, hl, h⟩⟩

private lemma margin_eq (f : Equiv.Perm (Fin n)) (hf : ∀ x, P B (f x) = P A x)
    {a b : Fin n} (e : Away a ≃ Away b) (hp : P B b = P A a) (w : K → ℕ) :
    (∑ x : Away a, w (P A x.val)) = ∑ x : Away a, w (P B (e x).val) := by
  have h : (∑ x, w (P A x)) = ∑ y, w (P B y) :=
    Fintype.sum_equiv f _ _ (fun x => congrArg w (hf x).symm)
  rw [Fintype.sum_eq_add_sum_subtype_ne (fun x => w (P A x)) a,
    Fintype.sum_eq_add_sum_subtype_ne (fun y => w (P B y)) b, hp] at h
  exact (Nat.add_left_cancel h).trans (Equiv.sum_comp e (fun y => w (P B y.val))).symm

private lemma extend_card (wa : WellFounded A) (wb : WellFounded B)
    {a b : Fin n} (e : Away a ≃ Away b)
    (he : ∀ x y, deleteVertex A a x y ↔ deleteVertex B b (e x) (e y))
    (hp : ∀ x, P B (e x).val = P A x.val) : Isomorphic A B := by
  have marks (x : Away a) :
      (A a x.val ↔ B b (e x).val) ∧ (A x.val a ↔ B (e x).val b) := by
    have hq := card_q e he x
    constructor
    · apply tick_iff
      have hi := pin A a x.val
      rw [← hp x, hq, pin B b (e x).val] at hi
      exact (Nat.add_left_cancel hi).symm
    · apply tick_iff
      have ho := pout A a x.val
      rw [← hp x, hq, pout B b (e x).val] at ho
      exact (Nat.add_left_cancel ho).symm
  let E := (Equiv.optionSubtypeNe a).symm.trans
    ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe b))
  have center : E a = b := by simp [E]
  have outside (x : Fin n) (hx : x ≠ a) : E x = (e ⟨x,hx⟩).val := by
    simp [E, Equiv.optionSubtypeNe_symm_of_ne hx]
  refine ⟨E, fun x y => ?_⟩
  by_cases hx : x = a
  · subst x
    rw [center]
    by_cases hy : y = a
    · subst y
      simp [center, wa.irrefl.irrefl a, wb.irrefl.irrefl b]
    rw [outside y hy]
    exact (marks ⟨y,hy⟩).1
  rw [outside x hx]
  by_cases hy : y = a
  · subst y
    rw [center]
    exact (marks ⟨x,hx⟩).2
  rw [outside y hy]
  exact he ⟨x,hx⟩ ⟨y,hy⟩

private lemma reconstruct (hn : 9 ≤ n) (wa : WellFounded A) (wb : WellFounded B)
    (a : Fin n)
    (unique : ∀ x, (P A x).1 + (P A x).2 = (P A a).1 + (P A a).2 → P A x = P A a)
    (tw : ∀ x y, (x ≠ a ∧ y ≠ a ∧ Q A a x = Q A a y) → P A x ≠ P A y →
      ∀ z, z ≠ a → (A x z ↔ A y z) ∧ (A z x ↔ A z y))
    (forest : (graph A a).IsAcyclic) (hd : HaveSameDeck A B) : Isomorphic A B := by
  obtain ⟨f,hf⟩ := degree_match hn wa wb hd
  obtain ⟨m,hm⟩ := hd
  let b := m a
  obtain ⟨e,he⟩ := hm a
  have hq (x : Away a) : Q A a x.val = Q B b (e x).val := card_q e he x
  have hp : P B b = P A a := center_pair wa wb f hf e hq unique
  let q (x : Away a) := Q A a x.val
  let p (x : Away a) := P A x.val
  let g (x : Away a) := P B (e x).val
  have left (x : Away a) : (graph A a).Adj (.inl (q x)) (.inr (p x)) :=
    edge (A := A) x (p x) ⟨x.val,rfl⟩ (step_pair wa a x.val)
  have right (x : Away a) : (graph A a).Adj (.inl (q x)) (.inr (g x)) := by
    refine edge (A := A) x (g x) ?_ ?_
    · obtain ⟨y,hy⟩ := f.surjective (e x).val
      exact ⟨y, (hf y).symm.trans (congrArg (P B) hy)⟩
    · rw [hq x]
      exact step_pair wb b (e x).val
  obtain ⟨r,hr⟩ := transport (graph A a) forest q p g left right (margin_eq f hf e hp)
  obtain ⟨d,hdg,hdD⟩ := adjust (deleteVertex A a) q p g
    (fun x y h h' z => tw x.val y.val ⟨x.property,y.property,h⟩ h' z.val z.property) r hr
  exact extend_card wa wb (d.trans e)
    (fun x y => (hdD x y).trans (he (d x) (d y))) (fun x => (hdg x).2)

end CardForest105613
end

theorem OMA.solution : OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn A B
  try dsimp only
  intro wa wb witness hd
  obtain ⟨a,unique,tw,forest⟩ := witness
  exact CardForest105613.reconstruct hn wa wb a unique tw forest hd
