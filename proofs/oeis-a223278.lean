import OMAStatements.S_oeis_a223278

-- Adapted from the existing graph walk proof. Extend at the bottom
-- and transfer the weight of that row to the preceding row.
open OMA.S_oeis_a223278 Finset PowerSeries

abbrev R := Fin 20 × Fin 20 × Fin 20 × Fin 20

abbrev W {n : ℕ} (x : Fin (n+1) → R) :=
  (∀ j, hrow (x j)) ∧ (∀ i : Fin n, ok (x i.castSucc) (x i.succ)) ∧ (x 0).1 = 0

def count (n : ℕ) (f : R → ℕ) :=
  ∑ x : Fin (n+1) → R, if W x then f (x (Fin.last n)) else 0

lemma total (n : ℕ) : a (n+1) = count n 1 := by
  rw [a,card_filter]
  refine sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  have e : (∀ i j : Fin (n+1), j.val = i.val+1 → ok (x i) (x j)) ↔
      ∀ i : Fin n, ok (x i.castSucc) (x i.succ) := by
    refine ⟨fun h i => h _ _ rfl,fun h i j d => ?_⟩
    let k : Fin n := ⟨i,by omega⟩
    rw [show j = k.succ from Fin.ext d]
    exact h k
  exact and_congr_right' (and_congr e ⟨fun h => h 0 rfl,fun h j g => (show j=0 from Fin.ext g).symm ▸ h⟩)

-- Three neighboring faces per label, verified from the vertices.
def N : Fin 20 → Finset (Fin 20)
  | 0 => {1,2,5}
  | 1 => {0,4,6}
  | 2 => {0,3,8}
  | 3 => {2,4,10}
  | 4 => {1,3,12}
  | 5 => {0,7,9}
  | 6 => {1,7,14}
  | 7 => {5,6,16}
  | 8 => {2,9,11}
  | 9 => {5,8,15}
  | 10 => {3,11,13}
  | 11 => {8,10,17}
  | 12 => {4,13,14}
  | 13 => {10,12,18}
  | 14 => {6,12,19}
  | 15 => {9,16,17}
  | 16 => {7,15,19}
  | 17 => {11,15,18}
  | 18 => {13,17,19}
  | _ => {14,16,18}

set_option maxHeartbeats 4000000 in
lemma memN : ∀ x y, y ∈ N x ↔ adj x y := by decide +kernel

lemma fil (x) : N x = univ.filter (adj x) := by ext; simp [memN]

def P (f : R → ℕ) (r : R) :=
  ∑ a ∈ N r.2.1, ∑ b ∈ N a,
    if b ∈ N r.1 ∧ b ∈ N r.2.2.1 then
      ∑ c ∈ N b, if c ∈ N r.2.1 ∧ c ∈ N r.2.2.2 then
        ∑ d ∈ N c, if d ∈ N r.2.2.1 then f (a,b,c,d) else 0
      else 0
    else 0

lemma step (n : ℕ) (f) : count (n+1) f = count n (P f) := by
  unfold count
  rw [← (Fin.snocEquiv (fun _ => R)).sum_comp,Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have e (r : R) : W (Fin.snoc x r : Fin (n+2) → R) ↔ W x ∧ hrow r ∧ ok (x (Fin.last n)) r := by
    simp only [W,Fin.forall_fin_succ' (n := n+1), Fin.forall_fin_succ' (n := n),
      Fin.succ_castSucc,Fin.succ_last,Fin.snoc_last,Fin.snoc_castSucc,Fin.snoc_apply_zero]
    tauto
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last]
  by_cases h : W x
  · simp only [e, iff_true_intro h, true_and, if_true, P, fil, sum_filter,
      Fintype.sum_prod_type, mem_filter, mem_univ, hrow, ok, ite_sum_zero]
    iterate 4 refine sum_congr rfl fun _ _ => ?_
    simp only [← ite_and, and_assoc, and_comm, and_left_comm]
  · simp only [e,h,false_and,if_false,sum_const_zero]

lemma base (f) : count 0 f = ∑ b ∈ N 0, ∑ c ∈ N b, ∑ d ∈ N c, f (0,b,c,d) := by
  unfold count
  rw [← (Equiv.funUnique (Fin 1) R).symm.sum_comp]
  simp only [fil,sum_filter,Fintype.sum_prod_type,ite_and,ite_sum_zero]
  rw [sum_eq_single (0 : Fin 20)]
  · simp [W,hrow,ite_and]
  · intro x _ hx; simp [W,hx]
  · simp

-- Each return after two steps contributes six extra continuations.
def deg (r : R) := 9 + (if r.1 = r.2.2.1 then 6 else 0) + (if r.2.1 = r.2.2.2 then 6 else 0)

set_option maxHeartbeats 6000000 in
lemma tab (r : R) (hr : hrow r) : P 1 r = deg r ∧ P deg r + 36 = 17 * deg r := by
  have h : ∀ a, ∀ b ∈ N a, ∀ c ∈ N b, ∀ d ∈ N c,
      P 1 (a,b,c,d) = deg (a,b,c,d) ∧ P deg (a,b,c,d)+36 = 17 * deg (a,b,c,d) := by decide +kernel
  exact h _ _ ((memN _ _).mpr hr.1) _ ((memN _ _).mpr hr.2.1) _ ((memN _ _).mpr hr.2.2)

lemma one (n : ℕ) : count (n+1) 1 = count n deg := by
  rw [step]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    exact (tab _ (hx.1 _)).1
  · rfl

lemma recA (k : ℕ) : a (k+3)+36*a (k+1) = 17*a (k+2) := by
  simp only [total,one]
  rw [step]
  simp only [count,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  split
  · rename_i hx
    exact (tab _ (hx.1 _)).2
  · simp

lemma v1 : a 1 = 27 := by simp only [total,base]; decide +kernel
lemma v2 : a 2 = 351 := by simp only [total,one,base]; decide +kernel

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a223278.main := by
  constructor
  · ring_nf
    ext (_|_|_|n) <;>
      simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,v1,v2] <;> try norm_num
    have e := congrArg (Nat.cast : ℕ → ℚ) (recA n)
    push_cast at e
    linarith
  · rintro (_|n) h
    · omega
    clear h
    have hs : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)
    rw [show -1 - ((n+1:ℕ):ℤ) = -((n+2:ℕ):ℤ) by omega, zpow_neg, zpow_natCast]
    field_simp
    induction n using Nat.twoStepInduction with
    | zero => rw [v1]; push_cast; grind
    | one => rw [v2]; push_cast; grind
    | more n h j =>
      have e := congrArg (Nat.cast : ℕ → ℝ) (recA n)
      push_cast at e
      simp only [Nat.add_assoc,Nat.reduceAdd,pow_add] at h j ⊢
      grind
