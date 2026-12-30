import OMAStatements.S_mo_268929

-- Reduction mo-268929.R2
-- Source: https://mathoverflow.net/questions/268929
-- Credit: @Aranduil

namespace OMA.R_mo_268929_R2

open OMA.S_mo_268929 Finset Filter

/-- The gap bound applies even to inputs with only one prime factor. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → ∃ t, m < t ∧ t < 2*m ∧ omega t = omega m

/-- Positive limsup for a sequence of finite linear programs. At size N the
variables are f(0),...,f(3N). Generate one inequality for each pair m,t of
consecutive occurrences of a common count ≥ 2 with m ≤ N and t < 2m.
There is no constraint from longer gaps. Allow additive error 1/(N+1)
in each inequality. No start, path or iterate occurs in this condition. -/
def H2 : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ∀ T : ℕ, ∃ N ≥ T, ∃ f : ℕ → ℚ,
    (∀ m ≤ 3*N, 0 ≤ f m ∧ f m ≤ 1) ∧
    (∀ m ≤ N, omega m < 2 → f m = 0) ∧
    (∀ m ≤ N, 2 ≤ omega m → ∀ t : ℕ, m < t → t < 2*m → omega t = omega m →
      (∀ j, m < j → j < t → omega j ≠ omega m) →
      f m ≤ f (m+t) + 1/((N:ℚ)+1)) ∧
    ε ≤ ∑ i ∈ range N, (1/((i:ℚ)+1) - 1/((i:ℚ)+2)) * f i

/-- Replace the entire power of the largest prime divisor by a fresh prime.
Bertrand gives the required interval, and its upper endpoint is composite. -/
lemma short_gap : H1 := by
  intro m hm
  have hm0 : m ≠ 0 := by omega
  have hn : m.primeFactors.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hd,hm0⟩⟩
  let p := m.primeFactors.max' hn
  have hpm : p ∈ m.primeFactors := max'_mem _ _
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hpm
  have he := hp.factorization_pos_of_dvd hm0 hd
  let a := p ^ m.factorization p
  let d := m / a
  have hpa : p ≤ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (show 1 ≤ m.factorization p from he)
  have ha : 1 < a := lt_of_lt_of_le hp.one_lt hpa
  have had : a*d = m := Nat.mul_div_cancel' (Nat.ordProj_dvd m p)
  have hd0 : d ≠ 0 := fun h => hm0 (by rw [← had,h,mul_zero])
  obtain ⟨q,hq,hl,hr⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  have hr' : q < 2*a := by
    refine lt_of_le_of_ne hr ?_
    intro h
    have := hq.eq_one_or_self_of_dvd 2 (by rw [h]; exact dvd_mul_right _ _)
    omega
  have hpd : p ∉ d.primeFactors :=
    fun h => Nat.not_dvd_ordCompl hp hm0 (Nat.mem_primeFactors.mp h).2.1
  have hqd : q ∉ d.primeFactors := by
    intro h
    have hqm : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr
      ⟨hq,dvd_trans (Nat.mem_primeFactors.mp h).2.1 (by rw [← had]; exact dvd_mul_left _ _),hm0⟩
    exact (hpa.trans_lt hl).not_ge (le_max' _ q hqm)
  have hmset : m.primeFactors = insert p d.primeFactors := by
    calc
      _ = (a*d).primeFactors := by rw [had]
      _ = _ := by
        rw [Nat.primeFactors_mul (by omega : a ≠ 0) hd0,
          show a.primeFactors = {p} from (Nat.primeFactors_pow p he.ne').trans hp.primeFactors,
          singleton_union]
  refine ⟨q*d, lt_of_eq_of_lt had.symm ?_, ?_, ?_⟩
  · exact Nat.mul_lt_mul_of_pos_right hl (Nat.pos_of_ne_zero hd0)
  · calc
      q*d < (2*a)*d := Nat.mul_lt_mul_of_pos_right hr' (Nat.pos_of_ne_zero hd0)
      _ = 2*m := by rw [mul_assoc,had]
  · unfold omega
    rw [hmset, Nat.primeFactors_mul hq.ne_zero hd0, hq.primeFactors,
      singleton_union, card_insert_of_notMem hpd, card_insert_of_notMem hqd]

lemma large_of_live (m : ℕ) (h : 2 ≤ omega m) : 1 < m := by
  by_contra! hle
  interval_cases m <;> simp [omega] at h

lemma edge (h : H1) (m : ℕ) (hm : 2 ≤ omega m) :
    m < next m ∧ next m < 2*m ∧ omega (next m) = omega m ∧
      ∀ j, m < j → j < next m → omega j ≠ omega m := by
  obtain ⟨t,ht,hu,he⟩ := h m (large_of_live m hm)
  let s := {j : ℕ | m < j ∧ omega j = omega m}
  have ht' : t ∈ s := ⟨ht,he⟩
  have hv := Nat.sInf_mem (show s.Nonempty from ⟨t,ht'⟩)
  exact ⟨hv.1,(Nat.sInf_le ht').trans_lt hu,hv.2,
    fun j hj hj' e => hj'.not_ge (Nat.sInf_le (show j ∈ s from ⟨hj,e⟩))⟩

/-- On any vertex that eventually dies, the feasible coordinates tend
uniformly to zero, despite the allowed error at every move. -/
lemma dying (k i : ℕ) (h : omega (step^[k] i) < 2) (δ : ℚ) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, ∀ f : ℕ → ℚ,
      (∀ m ≤ N, omega m < 2 → f m = 0) →
      (∀ m ≤ N, 2 ≤ omega m → f m ≤ f (step m) + 1/((N:ℚ)+1)) →
      f i ≤ δ := by
  induction k generalizing i δ with
  | zero =>
    filter_upwards [eventually_ge_atTop i] with N hN f hz _
    exact (hz i hN h).trans_le hd.le
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    have e : ∀ᶠ N : ℕ in atTop, 1/((N:ℚ)+1) < δ/2 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hd))
    filter_upwards [eventually_ge_atTop i, e, ih (step i) h (δ/2) (half_pos hd)]
      with N hN hsmall hnext f hz hs
    rcases lt_or_ge (omega i) 2 with hi|hi
    · exact (hz i hN hi).trans_le hd.le
    · linarith [hs i hN hi, hnext f hz hs]

lemma weight_pos (i : ℕ) : 0 < 1 / ((i:ℚ)+1) - 1 / ((i:ℚ)+2) :=
  sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by linarith))

lemma weights (n : ℕ) :
    ∑ i ∈ range n, (1/((i:ℚ)+1) - 1/((i:ℚ)+2)) = 1 - 1/((n:ℚ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

/-- A nonzero limiting objective cannot escape to infinity because
the tail of the weights after the first B terms is at most 1/(B+1). -/
lemma mass_bound (B N : ℕ) (hBN : B ≤ N) (f : ℕ → ℚ) (δ : ℚ) (hd : 0 < δ)
    (hu : ∀ i ≤ 3*N, 0 ≤ f i ∧ f i ≤ 1) (hs : ∀ i ∈ range B, f i ≤ δ) :
    ∑ i ∈ range N, (1/((i:ℚ)+1) - 1/((i:ℚ)+2)) * f i ≤ δ + 1/((B:ℚ)+1) := by
  let w := fun i : ℕ => 1/((i:ℚ)+1) - 1/((i:ℚ)+2)
  have he (n : ℕ) : ∑ i ∈ range n, w i = 1 - 1/((n:ℚ)+1) := weights n
  rw [← sum_range_add_sum_Ico _ hBN]
  apply add_le_add
  · calc
      _ ≤ ∑ i ∈ range B, w i * δ :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hs i hi) (weight_pos i).le
      _ = (1 - 1/((B:ℚ)+1)) * δ := by rw [← sum_mul,he]
      _ ≤ δ := mul_le_of_le_one_left hd.le (sub_le_self _ (by positivity))
  · calc
      _ ≤ ∑ i ∈ Ico B N, w i := by
        apply sum_le_sum
        intro i hi
        have hiN := (mem_Ico.mp hi).2
        exact mul_le_of_le_one_right (weight_pos i).le (hu i (by omega)).2
      _ ≤ 1/((B:ℚ)+1) := by
        have ht := sum_range_add_sum_Ico w hBN
        rw [he, he] at ht
        linarith [show 0 < 1/((N:ℚ)+1) by positivity]

theorem main : H1 → H2 → type_of% @OMA.S_mo_268929.main := by
  rintro h ⟨ε,he,hcert⟩
  by_contra hn
  have dies (m : ℕ) : ∃ k : ℕ, omega (step^[k] m) < 2 := by
    by_contra! hsurv
    have h0 : 2 ≤ omega m := hsurv 0
    exact hn ⟨m,large_of_live m h0,fun hp => by simp [omega, hp.primeFactors] at h0,hsurv⟩
  obtain ⟨B,hB⟩ := exists_nat_one_div_lt (half_pos he)
  have ev : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range B, ∀ f : ℕ → ℚ,
      (∀ m ≤ N, omega m < 2 → f m = 0) →
      (∀ m ≤ N, 2 ≤ omega m → f m ≤ f (step m) + 1/((N:ℚ)+1)) →
      f i ≤ ε/2 := by
    apply (range B).eventually_all.mpr
    intro i _
    obtain ⟨k,hk⟩ := dies i
    exact dying k i hk _ (half_pos he)
  obtain ⟨T,hT⟩ := eventually_atTop.mp (ev.and (eventually_ge_atTop B))
  obtain ⟨N,hN,f,hu,hz,hs,hlarge⟩ := hcert T
  have moves (m : ℕ) (hm : m ≤ N) (hl : 2 ≤ omega m) :
      f m ≤ f (step m) + 1/((N:ℚ)+1) := by
    obtain ⟨a,b,c,d⟩ := edge h m hl
    exact hs m hm hl (next m) a b c d
  obtain ⟨low,hBN⟩ := hT N hN
  have hb := mass_bound B N hBN f _ (half_pos he) hu (fun i hi => low i hi f hz moves)
  linarith

/-- Necessity. The indicator of the entire nonterminating set is feasible
even at zero error. One surviving start contributes a fixed positive mass. -/
theorem necessary (h : type_of% @OMA.S_mo_268929.main) : H2 := by
  classical
  obtain ⟨i,_,_,hi⟩ := h
  let live := fun m : ℕ => ∀ k : ℕ, 2 ≤ omega (step^[k] m)
  let f := fun m : ℕ => if live m then (1:ℚ) else 0
  have hf (m : ℕ) : 0 ≤ f m ∧ f m ≤ 1 := by unfold f; split <;> norm_num
  refine ⟨_,weight_pos i,?_⟩
  intro T
  let N := T+i+1
  refine ⟨N,by unfold N; omega,f,fun m _ => hf m,?_,?_,?_⟩
  · intro m _ hn
    exact if_neg (show ¬live m from fun h => hn.not_ge (h 0))
  · intro m _ hm t ha _ hc hd
    by_cases h : live m
    · obtain ⟨a,_,c,_⟩ := edge short_gap m hm
      have ht : next m = t := by
        apply le_antisymm
        · exact Nat.sInf_le (show t ∈ {j : ℕ | m < j ∧ omega j = omega m} from ⟨ha,hc⟩)
        · exact le_of_not_gt fun hl => hd _ a hl c
      have hh : live (m+t) := by
        intro k
        rw [← ht, ← show step m = m + next m from rfl, ← Function.iterate_succ_apply]
        exact h (k+1)
      change f m ≤ f (m+t) + _
      have hm' : f m = 1 := if_pos h
      have ht' : f (m+t) = 1 := if_pos hh
      rw [hm',ht']
      exact le_add_of_nonneg_right (by positivity)
    · have h0 : f m = 0 := if_neg h
      rw [h0]
      exact add_nonneg (hf _).1 (by positivity)
  · have hiN : i ∈ range N := mem_range.mpr (by unfold N; omega)
    have hfi : f i = 1 := if_pos (show live i from hi)
    have hx := single_le_sum (f := fun m : ℕ => (1/((m:ℚ)+1) - 1/((m:ℚ)+2)) * f m)
      (fun m _ => mul_nonneg (weight_pos m).le (hf m).1) hiN
    simpa only [hfi, mul_one] using hx

end OMA.R_mo_268929_R2
