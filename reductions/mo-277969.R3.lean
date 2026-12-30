import OMAStatements.S_mo_277969

-- Reduction mo-277969.R3 of the factorial series irrationality problem
-- Source: https://mathoverflow.net/questions/277969
-- Credit: @Aranduil

namespace OMA.R_mo_277969_R3

open Filter Topology Finset OMA.S_mo_277969

/-- Uniform power inequality for the successive ratios, including equality at k=1. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → 2 * k^k ≤ (k+1)^k

/-- An arithmetic criterion. Multiply by m! to clear a possible denominator
of the limit. The summands may keep their denominators. Choose a truncation depth
n independently. All three witnesses can be checked in finite rational arithmetic. -/
def H2 : Prop :=
  ∀ M : ℕ, ∃ m ≥ M, ∃ (n : ℕ) (z : ℤ),
    let s := ∑ i ∈ range n, ((i+1).factorial : ℚ) / ((i:ℚ)+1)^(i+1)
    (z:ℚ) < m.factorial * s ∧ m.factorial * (s + 2*(1/2:ℚ)^n) < z + 1

/-- Bernoulli's inequality supplies the entire power estimate. -/
lemma power_bound (k : ℕ) (hk : 1 ≤ k) : 2 * k^k ≤ (k+1)^k := by
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := one_add_mul_le_pow (a := 1 / (k:ℝ)) (by linarith [show 0 < 1 / (k:ℝ) by positivity]) k
  have e : (1 : ℝ) + k * (1 / (k:ℝ)) = 2 := by field_simp; ring
  rw [e, show (1:ℝ)+1/(k:ℝ) = (k+1)/(k:ℝ) by field_simp, div_pow,
    le_div_iff₀ (by positivity)] at h
  exact_mod_cast h

lemma geometric_control (h : H1) (n : ℕ) : term n ≤ (1/2:ℝ)^n := by
  induction n with
  | zero => norm_num [term]
  | succ n ih =>
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num))
    have hpow : (2:ℝ) * ((n:ℝ)+1)^(n+1) ≤ (((n:ℝ)+1)+1)^(n+1) := by
      exact_mod_cast h (n+1) (by omega)
    unfold term
    rw [Nat.factorial_succ (n+1), Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ _ (n+1)]
    field_simp
    push_cast
    linarith

lemma rational_sum (n : ℕ) :
    ((∑ i ∈ range n, ((i+1).factorial : ℚ) / ((i:ℚ)+1)^(i+1) : ℚ) : ℝ) =
      ∑ i ∈ range n, term i := by
  unfold term
  push_cast
  rfl

lemma convergence (h : H1) : Summable term :=
  Summable.of_nonneg_of_le (fun n => by unfold term; positivity) (geometric_control h)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

lemma enclosure (h : H1) (n : ℕ) :
    ∑ i ∈ range n, term i ≤ ∑' i : ℕ, term i ∧
    ∑' i : ℕ, term i ≤ (∑ i ∈ range n, term i) + 2*(1/2:ℝ)^n := by
  rw [← (convergence h).sum_add_tsum_nat_add n]
  refine ⟨le_add_of_nonneg_right (tsum_nonneg (fun _ => by unfold term; positivity)),
    add_le_add_right ?_ _⟩
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine le_trans (Summable.tsum_le_tsum (fun k => geometric_control h (k+n))
    ((summable_nat_add_iff n).mpr (convergence h)) ((summable_nat_add_iff n).mpr hg)) ?_
  simp_rw [pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- An irrational limit gives
certificates at every multiplier and at all sufficiently large depths. -/
lemma certificate_of_irrational (hs : Summable term) (hi : Irrational (∑' i, term i)) :
    H2 := by
  intro m
  let L := (m.factorial:ℝ) * ∑' i, term i
  have hir : Irrational L := hi.natCast_mul (Nat.factorial_ne_zero m)
  have hlo : (⌊L⌋:ℝ) < L := lt_of_le_of_ne (Int.floor_le _) (hir.ne_int _).symm
  have ht := hs.hasSum.tendsto_sum_nat
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2
  have ht' := (ht.add he).const_mul (m.factorial : ℝ)
  rw [mul_zero, add_zero] at ht'
  obtain ⟨n,h1,h2⟩ := (((ht.const_mul (m.factorial:ℝ)).eventually_const_lt hlo).and
    (ht'.eventually_lt_const (Int.lt_floor_add_one L))).exists
  refine ⟨m,le_rfl,n,⌊L⌋,?_⟩
  dsimp only
  constructor
  · apply (Rat.cast_lt (K := ℝ)).mp
    rw [Rat.cast_mul, rational_sum]
    push_cast
    exact h1
  · apply (Rat.cast_lt (K := ℝ)).mp
    rw [Rat.cast_mul, Rat.cast_add, rational_sum]
    push_cast
    exact h2

theorem main : H1 → H2 → type_of% @OMA.S_mo_277969.main := by
  intro h test
  refine ⟨convergence h, ?_⟩
  rintro ⟨q,hq⟩
  obtain ⟨m,hm,n,z,hlo,hhi⟩ := test q.den
  obtain ⟨a,ha⟩ := Nat.dvd_factorial q.den_pos hm
  have hInt : (m.factorial:ℝ) * (∑' i, term i) = ((a:ℤ)*q.num : ℤ) := by
    rw [← hq, Rat.cast_def, ha]
    push_cast
    have hd : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    field_simp
  have hlow := (Rat.cast_lt (K := ℝ)).mpr hlo
  have hhigh := (Rat.cast_lt (K := ℝ)).mpr hhi
  rw [Rat.cast_mul, rational_sum] at hlow
  rw [Rat.cast_mul, Rat.cast_add, rational_sum] at hhigh
  push_cast at hlow hhigh
  obtain ⟨l,u⟩ := enclosure h n
  have h₁ := hlow.trans_le (mul_le_mul_of_nonneg_left l (by positivity))
  have h₂ := (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (m.factorial:ℝ))).trans_lt hhigh
  rw [hInt] at h₁ h₂
  have : z < (a:ℤ)*q.num := by exact_mod_cast h₁
  have : (a:ℤ)*q.num < z + 1 := by exact_mod_cast h₂
  omega

end OMA.R_mo_277969_R3
