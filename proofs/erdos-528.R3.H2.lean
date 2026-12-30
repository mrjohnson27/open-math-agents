import OMAReductions.R_erdos_528_R3
import Mathlib

/-!
# Kesten's High-Dimensional Asymptotic for Self-Avoiding Walks (`erdos-528.R3.H2`)

Proves `C k - (2 * k - 1 - 1 / (2 * k)) = O(1 / k^2)` as `k → ∞`:
1. **Limit existence**: `f (m + n) k ≤ f m k * f n k` and `1 ≤ f n k` give Fekete's limit
   `(f n k : ℝ) ^ (1 / (n : ℝ)) → C k` for all `k ≥ 1`.
2. **Upper bound (`C k ≤ 2 * k - 1 - 1 / (2 * k) + 1 / (2 * k ^ 2)`)**:
   A 3-state transfer matrix for non-backtracking walks avoiding 4-cycles (straight / turn / U-turn)
   with an explicit positive super-eigenvector yields `f n k ≤ A * λ ^ n`.
3. **Lower bound (`C k ≥ 2 * k - 1 - 1 / (2 * k) - O(1 / k ^ 2)`)**:
   Last-visit loop erasure injects every non-backtracking walk `L ∈ NB_n` into a self-avoiding
   walk `γ` of length `m ≤ n` plus `m + 1` closed non-backtracking excursions, yielding
   `C k ≥ (2 * k - 1) / Q_NB(1 / (2 * k - 1))`. Exact Fourier analysis on `[-π, π]^k` identifies
   `Q_NB(x) ≤ ((1 - x ^ 2) / (1 + (2 * k - 1) * x ^ 2)) * I_k`, where Watson's integral
   `I_k = k * ∫_0^∞ (e ^ (-u) * I_0(u)) ^ k du` satisfies `I_k ≤ 1 + 1 / (2 * k) + 3 / (4 * k ^ 2) + 8 / k ^ 3`
   for `k ≥ 50` via `I_0(u) ≤ exp(u ^ 2 / 4)` and Gaussian tail bounds.
-/

namespace OMA.Erdos528H2

open Filter Asymptotics MeasureTheory Finset Real
open scoped Topology BigOperators ENNReal

open OMA.S_erdos_528

/-! ### Section 1: Steps, walks as lists, and equivalence with `IsSelfAvoidingWalk` -/

abbrev Step (k : ℕ) := Fin k × Bool

def negStep {k : ℕ} (s : Step k) : Step k := (s.1, !s.2)

@[simp] lemma negStep_negStep {k : ℕ} (s : Step k) : negStep (negStep s) = s := by
  rcases s with ⟨j, b⟩
  simp [negStep]

lemma negStep_ne_self {k : ℕ} (s : Step k) : negStep s ≠ s := by
  rcases s with ⟨j, b⟩
  cases b <;> simp [negStep]

lemma negStep_injective (k : ℕ) : Function.Injective (@negStep k) := by
  intro a b h
  simpa using congrArg negStep h

def stepVec {k : ℕ} (s : Step k) : Fin k → ℤ :=
  fun j => if j = s.1 then (if s.2 then 1 else -1) else 0

lemma stepVec_negStep {k : ℕ} (s : Step k) : stepVec (negStep s) = -stepVec s := by
  funext j
  rcases s with ⟨i, b⟩
  cases b <;> by_cases h : j = i <;> simp [stepVec, negStep, h]

lemma stepVec_injective {k : ℕ} : Function.Injective (@stepVec k) := by
  intro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have h1 := congrFun h i₁
  simp only [stepVec, ↓reduceIte] at h1
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceIte] at h1
    cases b₁ <;> cases b₂ <;> simp_all
  · simp [hi] at h1
    cases b₁ <;> simp at h1

lemma sum_abs_stepVec {k : ℕ} (s : Step k) : ∑ j : Fin k, |stepVec s j| = 1 := by
  rw [Finset.sum_eq_single s.1]
  · rcases s with ⟨i, b⟩; cases b <;> simp [stepVec]
  · intro j _ hj; simp [stepVec, hj]
  · intro h; exact absurd (Finset.mem_univ s.1) h

lemma exists_stepVec_of_sum_abs_eq_one {k : ℕ} {v : Fin k → ℤ}
    (hv : ∑ j : Fin k, |v j| = 1) : ∃ s : Step k, v = stepVec s := by
  have hne : ∃ j : Fin k, |v j| ≠ 0 := by
    by_contra h
    push Not at h
    have h0 : ∑ j : Fin k, |v j| = 0 := Finset.sum_eq_zero (fun j _ => h j)
    omega
  obtain ⟨j₀, hj₀⟩ := hne
  have hge1 : 1 ≤ |v j₀| := by
    have := abs_nonneg (v j₀); omega
  have hle1 : |v j₀| ≤ 1 := by
    have hle := Finset.single_le_sum (f := fun j => |v j|)
      (fun j _ => abs_nonneg (v j)) (Finset.mem_univ j₀)
    omega
  have habs : |v j₀| = 1 := le_antisymm hle1 hge1
  have hother : ∀ j : Fin k, j ≠ j₀ → v j = 0 := by
    intro j hj
    have hsum : ∑ i ∈ Finset.univ.erase j₀, |v i| = 0 := by
      have h1 := Finset.add_sum_erase Finset.univ (fun i => |v i|) (Finset.mem_univ j₀)
      omega
    have h0 : |v j| = 0 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => abs_nonneg (v i))).mp hsum j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    exact abs_eq_zero.mp h0
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp habs with hpos | hneg
  · refine ⟨(j₀, true), ?_⟩
    funext j
    by_cases h : j = j₀
    · subst h; simp [stepVec, hpos]
    · simp [stepVec, h, hother j h]
  · refine ⟨(j₀, false), ?_⟩
    funext j
    by_cases h : j = j₀
    · subst h; simp [stepVec, hneg]
    · simp [stepVec, h, hother j h]

lemma card_step (k : ℕ) : Fintype.card (Step k) = 2 * k := by
  simp [Step, mul_comm]

def posOf {k : ℕ} (L : List (Step k)) : Fin k → ℤ :=
  (L.map stepVec).sum

@[simp] lemma posOf_nil {k : ℕ} : posOf ([] : List (Step k)) = 0 := rfl

@[simp] lemma posOf_cons {k : ℕ} (s : Step k) (L : List (Step k)) :
    posOf (s :: L) = stepVec s + posOf L := by
  simp [posOf]

@[simp] lemma posOf_append {k : ℕ} (L₁ L₂ : List (Step k)) :
    posOf (L₁ ++ L₂) = posOf L₁ + posOf L₂ := by
  simp [posOf, List.map_append, List.sum_append]

def walkOfList {k : ℕ} (L : List (Step k)) (i : Fin (L.length + 1)) : Fin k → ℤ :=
  posOf (L.take i.val)

def walkOfFn {k n : ℕ} (s : Fin n → Step k) (i : Fin (n + 1)) : Fin k → ℤ :=
  posOf ((List.ofFn s).take i.val)

lemma walkOfFn_zero {k n : ℕ} (s : Fin n → Step k) : walkOfFn s 0 = 0 := by
  simp [walkOfFn]

lemma walkOfFn_succ {k n : ℕ} (s : Fin n → Step k) (i : Fin n) :
    walkOfFn s i.succ = walkOfFn s i.castSucc + stepVec (s i) := by
  unfold walkOfFn
  have hlt : i.val < (List.ofFn s).length := by simp [i.isLt]
  rw [Fin.val_succ, List.take_add_one, List.getElem?_eq_getElem hlt]
  simp [Fin.val_castSucc]

lemma walkOfFn_step {k n : ℕ} (s : Fin n → Step k) (i : Fin n) :
    ∑ j : Fin k, |walkOfFn s i.succ j - walkOfFn s i.castSucc j| = 1 := by
  have h : ∀ j, walkOfFn s i.succ j - walkOfFn s i.castSucc j = stepVec (s i) j := by
    intro j
    rw [walkOfFn_succ]
    simp
  simp_rw [h]
  exact sum_abs_stepVec (s i)

lemma walkOfFn_injective {k n : ℕ} : Function.Injective (@walkOfFn k n) := by
  intro s₁ s₂ h
  funext i
  have h1 := congrFun h i.succ
  have h0 := congrFun h i.castSucc
  rw [walkOfFn_succ, walkOfFn_succ, h0] at h1
  exact stepVec_injective (add_left_cancel h1)

lemma exists_fn_of_saw {k n : ℕ} {w : Fin (n + 1) → (Fin k → ℤ)}
    (hw0 : w 0 = 0) (hw1 : ∀ i : Fin n, ∑ j, |w i.succ j - w i.castSucc j| = 1) :
    ∃ s : Fin n → Step k, walkOfFn s = w := by
  choose s hs using fun i : Fin n => exists_stepVec_of_sum_abs_eq_one (hw1 i)
  refine ⟨s, ?_⟩
  funext ⟨m, hm⟩
  induction m with
  | zero =>
    change walkOfFn s 0 = w 0
    rw [walkOfFn_zero, hw0]
  | succ m ih =>
    have hlt : m < n := by omega
    have hsucc : (⟨m + 1, hm⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).succ := rfl
    have hcast : (⟨m, by omega⟩ : Fin (n + 1)) = (⟨m, hlt⟩ : Fin n).castSucc := rfl
    rw [hsucc, walkOfFn_succ, ← hcast, ih (by omega), ← hs ⟨m, hlt⟩]
    funext j
    simp only [Pi.add_apply, hcast]
    abel

def IsSAWFn {k n : ℕ} (s : Fin n → Step k) : Prop :=
  Function.Injective (walkOfFn s)

noncomputable def sawFinset (n k : ℕ) : Finset (Fin n → Step k) := by
  classical
  exact Finset.univ.filter IsSAWFn

lemma f_eq_card_sawFinset (n k : ℕ) : f n k = (sawFinset n k).card := by
  classical
  unfold f sawFinset
  have hbij : {w : Fin (n + 1) → (Fin k → ℤ) | IsSelfAvoidingWalk n k w} =
      walkOfFn '' (Finset.univ.filter (@IsSAWFn k n) : Set (Fin n → Step k)) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw0, hw1, hwinj⟩
      obtain ⟨s, rfl⟩ := exists_fn_of_saw hw0 hw1
      exact ⟨s, hwinj, rfl⟩
    · rintro ⟨s, hsinj, rfl⟩
      exact ⟨walkOfFn_zero s, walkOfFn_step s, hsinj⟩
  rw [hbij, Set.ncard_image_of_injective _ walkOfFn_injective, Set.ncard_coe_finset]

lemma f_pos (n k : ℕ) (hk : 1 ≤ k) : 0 < f n k := by
  rw [f_eq_card_sawFinset]
  classical
  refine Finset.card_pos.mpr ⟨fun _ => (⟨0, hk⟩, true), ?_⟩
  simp only [sawFinset, Finset.mem_filter, Finset.mem_univ, true_and, IsSAWFn]
  intro i₁ i₂ h
  have hval : ∀ i : Fin (n + 1), walkOfFn (fun _ : Fin n => ((⟨0, hk⟩ : Fin k), true)) i ⟨0, hk⟩ = i.val := by
    intro ⟨m, hm⟩
    induction m with
    | zero => simp [walkOfFn]
    | succ m ih =>
      have hlt : m < n := by omega
      have := walkOfFn_succ (fun _ : Fin n => ((⟨0, hk⟩ : Fin k), true)) ⟨m, hlt⟩
      have h1 := congrFun this ⟨0, hk⟩
      simp only [Pi.add_apply, stepVec, ↓reduceIte] at h1
      change walkOfFn _ ⟨m + 1, hm⟩ ⟨0, hk⟩ = _
      change walkOfFn _ ⟨m + 1, hm⟩ ⟨0, hk⟩ = walkOfFn _ ⟨m, by omega⟩ ⟨0, hk⟩ + 1 at h1
      rw [h1, ih (by omega)]
      push_cast; ring
  have h0 := congrFun h ⟨0, hk⟩
  rw [hval i₁, hval i₂] at h0
  exact Fin.ext (Int.ofNat.inj h0)

/-! ### Section 2: Submultiplicativity and Fekete limit existence for `f n k` -/

lemma f_submul (k m n : ℕ) : f (m + n) k ≤ f m k * f n k := by
  classical
  rw [f_eq_card_sawFinset, f_eq_card_sawFinset, f_eq_card_sawFinset, ← Finset.card_product]
  let split : (Fin (m + n) → Step k) → (Fin m → Step k) × (Fin n → Step k) :=
    fun s => (fun i => s ⟨i.val, by omega⟩, fun j => s ⟨m + j.val, by omega⟩)
  refine Finset.card_le_card_of_injOn split ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, sawFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    simp only [Finset.mem_coe, Finset.mem_product, sawFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, split]
    have htake1 : ∀ r ≤ m, (List.ofFn (fun i : Fin m => s ⟨i.val, by omega⟩)).take r =
        (List.ofFn s).take r := by
      intro r hr
      refine List.ext_getElem (by simp; omega) ?_
      intro a ha1 ha2
      simp
    have htake2 : ∀ r ≤ n, (List.ofFn s).take (m + r) =
        (List.ofFn s).take m ++ (List.ofFn (fun j : Fin n => s ⟨m + j.val, by omega⟩)).take r := by
      intro r hr
      refine List.ext_getElem (by simp) ?_
      intro a ha1 ha2
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_append]
      split_ifs with hlt
      · rw [List.getElem_take, List.getElem_ofFn]
      · simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.le_add_right m n)] at hlt ⊢
        rw [List.getElem_take, List.getElem_ofFn]
        congr 1
        ext; dsimp; omega
    constructor
    · intro i₁ i₂ heq
      have h1 : walkOfFn s ⟨i₁.val, by omega⟩ = walkOfFn s ⟨i₂.val, by omega⟩ := by
        unfold walkOfFn at heq ⊢
        rwa [← htake1 i₁.val (by omega), ← htake1 i₂.val (by omega)]
      have hval := congrArg Fin.val (hs h1)
      exact Fin.ext (by dsimp at hval; exact hval)
    · intro j₁ j₂ heq
      have h1 : walkOfFn s ⟨m + j₁.val, by omega⟩ = walkOfFn s ⟨m + j₂.val, by omega⟩ := by
        unfold walkOfFn at heq ⊢
        rw [htake2 j₁.val (by omega), htake2 j₂.val (by omega), posOf_append, posOf_append, heq]
      have hval := congrArg Fin.val (hs h1)
      exact Fin.ext (by dsimp at hval; omega)
  · intro s₁ _ s₂ _ h
    simp only [split, Prod.mk.injEq] at h
    funext ⟨i, hi⟩
    by_cases him : i < m
    · exact congrFun h.1 ⟨i, him⟩
    · have := congrFun h.2 ⟨i - m, by omega⟩
      dsimp at this
      have heq : (⟨m + (i - m), by omega⟩ : Fin (m + n)) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
      rwa [heq] at this

lemma tendsto_C (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (C k)) := by
  let a : ℕ → ℝ := fun n => Real.log (f n k : ℝ)
  have hsub : Subadditive a := by
    intro m n
    dsimp [a]
    have hm : (0 : ℝ) < f m k := Nat.cast_pos.mpr (f_pos m k hk)
    have hn : (0 : ℝ) < f n k := Nat.cast_pos.mpr (f_pos n k hk)
    have hmn : (0 : ℝ) < f (m + n) k := Nat.cast_pos.mpr (f_pos (m + n) k hk)
    rw [← Real.log_mul hm.ne' hn.ne']
    exact Real.log_le_log hmn (by exact_mod_cast f_submul k m n)
  have hbdd : BddBelow (Set.range (fun n : ℕ => a n / n)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : (1 : ℝ) ≤ f n k := by exact_mod_cast f_pos n k hk
      exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg n)
  have hlim : Tendsto (fun n : ℕ => a n / n) atTop (𝓝 hsub.lim) := hsub.tendsto_lim hbdd
  have hexp : Tendsto (fun n : ℕ => (f n k : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 (Real.exp hsub.lim)) := by
    refine (Real.continuous_exp.tendsto hsub.lim |>.comp hlim).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < f n k := Nat.cast_pos.mpr (f_pos n k hk)
    simp only [Function.comp_apply, a, Real.rpow_def_of_pos hpos, div_eq_mul_inv, one_mul]
  have hC : C k = Real.exp hsub.lim := hexp.limUnder_eq
  rwa [hC]

lemma C_le_of_eventually_le {k : ℕ} (hk : 1 ≤ k) {A μ : ℝ} (hA : 0 < A) (hμ : 0 < μ)
    (h : ∀ᶠ n : ℕ in atTop, (f n k : ℝ) ≤ A * μ ^ n) : C k ≤ μ := by
  have hlim := tendsto_C k hk
  have hle : ∀ᶠ n : ℕ in atTop, (f n k : ℝ) ^ (1 / (n : ℝ)) ≤ A ^ (1 / (n : ℝ)) * μ := by
    filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    calc (f n k : ℝ) ^ (1 / (n : ℝ))
        ≤ (A * μ ^ n) ^ (1 / (n : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by positivity)
      _ = A ^ (1 / (n : ℝ)) * (μ ^ n) ^ (1 / (n : ℝ)) :=
          Real.mul_rpow hA.le (pow_nonneg hμ.le n)
      _ = A ^ (1 / (n : ℝ)) * μ := by
          rw [← Real.rpow_natCast μ n, ← Real.rpow_mul hμ.le]
          have : (n : ℝ) * (1 / (n : ℝ)) = 1 := mul_one_div_cancel hn_pos.ne'
          rw [this, Real.rpow_one]
  have hrhs : Tendsto (fun n : ℕ => A ^ (1 / (n : ℝ)) * μ) atTop (𝓝 (1 * μ)) := by
    have h1 : Tendsto (fun n : ℕ => A ^ (1 / (n : ℝ))) atTop (𝓝 (A ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hA.ne').tendsto.comp tendsto_one_div_atTop_nhds_zero_nat
    rw [Real.rpow_zero] at h1
    exact h1.mul_const μ
  rw [one_mul] at hrhs
  exact le_of_tendsto_of_tendsto hlim hrhs hle

/-! ### Section 3: Upper bound `C k ≤ 2 * k - 1 - 1 / (2 * k) + 1 / (2 * k ^ 2)` via 3-state no-4-cycle transfer -/

def IsNBList {k : ℕ} : List (Step k) → Prop
  | [] => True
  | [_] => True
  | s₁ :: s₂ :: rest => s₂ ≠ negStep s₁ ∧ IsNBList (s₂ :: rest)

instance decIsNBList {k : ℕ} : ∀ L : List (Step k), Decidable (IsNBList L)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | _s₁ :: s₂ :: rest => @instDecidableAnd _ _ inferInstance (decIsNBList (s₂ :: rest))

lemma isNBList_iff_getElem {k : ℕ} (L : List (Step k)) :
    IsNBList L ↔ ∀ (i : ℕ) (h : i + 1 < L.length), L[i + 1] ≠ negStep (L[i]'(by omega)) := by
  induction L with
  | nil => simp [IsNBList]
  | cons a rest ih =>
    cases rest with
    | nil => simp [IsNBList]
    | cons b tail =>
      simp only [IsNBList, ih]
      constructor
      · rintro ⟨hab, hrest⟩ i hi
        cases i with
        | zero => exact hab
        | succ i => exact hrest i (by simpa using hi)
      · intro h
        refine ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using hi)⟩

def IsNo4Fn {k n : ℕ} (s : Fin n → Step k) : Prop :=
  (∀ (i : ℕ) (h : i + 1 < n), s ⟨i + 1, h⟩ ≠ negStep (s ⟨i, by omega⟩)) ∧
  (∀ (i : ℕ) (h : i + 3 < n),
    stepVec (s ⟨i, by omega⟩) + stepVec (s ⟨i + 1, by omega⟩) +
    stepVec (s ⟨i + 2, by omega⟩) + stepVec (s ⟨i + 3, h⟩) ≠ 0)

lemma isNo4Fn_of_isSAWFn {k n : ℕ} {s : Fin n → Step k} (hs : IsSAWFn s) : IsNo4Fn s := by
  constructor
  · intro i hi hEq
    have h2 : walkOfFn s ⟨i + 2, by omega⟩ = walkOfFn s ⟨i, by omega⟩ := by
      have s1 := walkOfFn_succ s ⟨i, by omega⟩
      have s2 := walkOfFn_succ s ⟨i + 1, hi⟩
      change walkOfFn s ⟨i + 1, by omega⟩ = walkOfFn s ⟨i, by omega⟩ + stepVec (s ⟨i, by omega⟩) at s1
      change walkOfFn s ⟨i + 2, by omega⟩ = walkOfFn s ⟨i + 1, by omega⟩ + stepVec (s ⟨i + 1, hi⟩) at s2
      rw [s2, s1, hEq, stepVec_negStep, add_assoc, add_neg_cancel, add_zero]
    have hfin := congrArg Fin.val (hs h2)
    dsimp at hfin; omega
  · intro i hi hzero
    have h4 : walkOfFn s ⟨i + 4, by omega⟩ = walkOfFn s ⟨i, by omega⟩ := by
      have s1 := walkOfFn_succ s ⟨i, by omega⟩
      have s2 := walkOfFn_succ s ⟨i + 1, by omega⟩
      have s3 := walkOfFn_succ s ⟨i + 2, by omega⟩
      have s4 := walkOfFn_succ s ⟨i + 3, hi⟩
      change walkOfFn s ⟨i + 1, by omega⟩ = walkOfFn s ⟨i, by omega⟩ + stepVec (s ⟨i, by omega⟩) at s1
      change walkOfFn s ⟨i + 2, by omega⟩ = walkOfFn s ⟨i + 1, by omega⟩ + stepVec (s ⟨i + 1, by omega⟩) at s2
      change walkOfFn s ⟨i + 3, by omega⟩ = walkOfFn s ⟨i + 2, by omega⟩ + stepVec (s ⟨i + 2, by omega⟩) at s3
      change walkOfFn s ⟨i + 4, by omega⟩ = walkOfFn s ⟨i + 3, by omega⟩ + stepVec (s ⟨i + 3, hi⟩) at s4
      rw [s4, s3, s2, s1]
      have hassoc : walkOfFn s ⟨i, by omega⟩ + stepVec (s ⟨i, by omega⟩) +
          stepVec (s ⟨i + 1, by omega⟩) + stepVec (s ⟨i + 2, by omega⟩) +
          stepVec (s ⟨i + 3, hi⟩) =
          walkOfFn s ⟨i, by omega⟩ + (stepVec (s ⟨i, by omega⟩) +
          stepVec (s ⟨i + 1, by omega⟩) + stepVec (s ⟨i + 2, by omega⟩) +
          stepVec (s ⟨i + 3, hi⟩)) := by abel
      rw [hassoc, hzero, add_zero]
    have hfin := congrArg Fin.val (hs h4)
    dsimp at hfin; omega

def endState {k n : ℕ} (hn : 2 ≤ n) (s : Fin n → Step k) : Fin 3 :=
  if s ⟨n - 1, by omega⟩ = s ⟨n - 2, by omega⟩ then 0
  else if h3 : 3 ≤ n then
    if s ⟨n - 1, by omega⟩ = negStep (s ⟨n - 3, by omega⟩) then 2 else 1
  else 1

lemma card_no4_upper {k : ℕ} (hk : 4 ≤ k) :
    C k ≤ 2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ) ^ 2) := by
  classical
  set K : ℝ := (k : ℝ)
  have hK4 : (4 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
  have hKpos : 0 < K := by linarith
  let lam : ℝ := 2 * K - 1 - 1 / (2 * K) + 1 / (2 * K ^ 2)
  have hlam_gt2 : 2 < lam := by
    dsimp [lam]
    have h1 : 1 / (2 * K) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 : 0 ≤ 1 / (2 * K ^ 2) := by positivity
    linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam1_pos : 0 < lam - 1 := by linarith
  let v0 : ℝ := (2 * K - 2) / (lam - 1)
  let v1 : ℝ := 1
  let v2 : ℝ := (v0 + 2 * K - 3) / lam
  have hv0_pos : 0 < v0 := div_pos (by linarith) hlam1_pos
  have hv2_pos : 0 < v2 := div_pos (by linarith) hlam_pos
  have hpoly : 0 ≤ lam ^ 3 - (2 * K - 2) * lam ^ 2 - (2 * K - 2) * lam - 1 := by
    have hK0 : K ≠ 0 := hKpos.ne'
    have hident : lam ^ 3 - (2 * K - 2) * lam ^ 2 - (2 * K - 2) * lam - 1 =
        (8 * K ^ 6 - 4 * K ^ 5 - 14 * K ^ 4 + 11 * K ^ 3 + K ^ 2 - 3 * K + 1) / (8 * K ^ 6) := by
      dsimp [lam]; field_simp [hK0]; ring
    rw [hident]
    apply div_nonneg _ (by positivity)
    have h1 : 0 ≤ 8 * K ^ 6 - 4 * K ^ 5 - 14 * K ^ 4 := by
      have : 0 ≤ (8 * K ^ 2 - 4 * K - 14) * K ^ 4 := mul_nonneg (by nlinarith) (pow_nonneg hKpos.le 4)
      linarith
    have h2 : 0 ≤ 11 * K ^ 3 + K ^ 2 - 3 * K + 1 := by nlinarith [sq_nonneg K]
    linarith
  have hrow0 : v0 + (2 * K - 2) * v1 ≤ lam * v0 := by
    have h : (lam - 1) * v0 = 2 * K - 2 := mul_div_cancel₀ _ hlam1_pos.ne'
    dsimp [v1]; linarith
  have hrow2 : v0 + (2 * K - 3) * v1 ≤ lam * v2 := by
    have h : lam * v2 = v0 + 2 * K - 3 := mul_div_cancel₀ _ hlam_pos.ne'
    dsimp [v1]; linarith
  have hrow1 : v0 + (2 * K - 3) * v1 + v2 ≤ lam * v1 := by
    dsimp [v1]
    rw [mul_one]
    have hmul : (v0 + 2 * K - 3) * (lam + 1) ≤ lam ^ 2 := by
      have hsub : (lam - 1) * (v0 + 2 * K - 3) = (2 * K - 2) + (2 * K - 3) * (lam - 1) := by
        have h : (lam - 1) * v0 = 2 * K - 2 := mul_div_cancel₀ _ hlam1_pos.ne'
        linarith
      have h2 : (lam - 1) * ((v0 + 2 * K - 3) * (lam + 1)) =
          ((2 * K - 2) + (2 * K - 3) * (lam - 1)) * (lam + 1) := by
        linear_combination (lam + 1) * hsub
      have h3 : ((2 * K - 2) + (2 * K - 3) * (lam - 1)) * (lam + 1) ≤ (lam - 1) * lam ^ 2 := by
        linarith
      nlinarith
    have hv2' : v2 * lam = v0 + 2 * K - 3 := div_mul_cancel₀ _ hlam_pos.ne'
    nlinarith
  let wt : Fin 3 → ℝ := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2
  let no4Set (n : ℕ) : Finset (Fin n → Step k) := Finset.univ.filter IsNo4Fn
  let W (n : ℕ) (hn : 2 ≤ n) : ℝ := ∑ s ∈ no4Set n, wt (endState hn s)
  have hstepW : ∀ n (hn : 2 ≤ n), W (n + 1) (by omega) ≤ lam * W n hn := by
    intro n hn
    let drop : (Fin (n + 1) → Step k) → Fin n → Step k := fun s i => s i.castSucc
    let ext : (Fin n → Step k) → Step k → (Fin (n + 1) → Step k) :=
      fun s t i => if h : i.val < n then s ⟨i.val, h⟩ else t
    have hdrop_mem : ∀ s ∈ no4Set (n + 1), drop s ∈ no4Set n := by
      intro s hs
      simp only [no4Set, Finset.mem_filter, Finset.mem_univ, true_and, IsNo4Fn] at hs ⊢
      exact ⟨fun i hi => hs.1 i (by omega), fun i hi => hs.2 i (by omega)⟩
    have hsum_split : W (n + 1) (by omega) =
        ∑ s ∈ no4Set n, ∑ t ∈ (Finset.univ.filter (fun t : Step k => ext s t ∈ no4Set (n + 1))),
          wt (endState (by omega) (ext s t)) := by
      unfold W
      rw [← Finset.sum_fiberwise_of_maps_to (g := drop) (s := no4Set (n + 1)) (t := no4Set n) hdrop_mem]
      refine Finset.sum_congr rfl fun s hs => ?_
      refine Finset.sum_bij (fun s' _ => s' (Fin.last n)) ?_ ?_ ?_ ?_
      · intro s' hs'
        simp only [Finset.mem_filter] at hs' ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have heq : ext s (s' (Fin.last n)) = s' := by
          funext ⟨i, hi⟩
          simp only [ext]
          split_ifs with hlt
          · exact (congrFun hs'.2 ⟨i, hlt⟩).symm
          · have : (⟨i, hi⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
            rw [this]
        rw [heq]; exact hs'.1
      · intro s₁ hs₁ s₂ hs₂ hlast
        simp only [Finset.mem_filter] at hs₁ hs₂
        funext ⟨i, hi⟩
        by_cases hlt : i < n
        · exact (congrFun hs₁.2 ⟨i, hlt⟩).trans (congrFun hs₂.2 ⟨i, hlt⟩).symm
        · have : (⟨i, hi⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
          rw [this]; exact hlast
      · intro t ht
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
        refine ⟨ext s t, ⟨ht, ?_⟩, ?_⟩
        · funext i; simp [drop, ext, i.isLt]
        · simp [ext]
      · intro s' hs'
        simp only [Finset.mem_filter] at hs'
        have heq : ext s (s' (Fin.last n)) = s' := by
          funext ⟨i, hi⟩
          simp only [ext]
          split_ifs with hlt
          · exact (congrFun hs'.2 ⟨i, hlt⟩).symm
          · have : (⟨i, hi⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by dsimp; omega)
            rw [this]
        rw [heq]
    rw [hsum_split, Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    simp only [no4Set, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    let a : Step k := s ⟨n - 1, by omega⟩
    let b : Step k := s ⟨n - 2, by omega⟩
    have hab_ne : a ≠ negStep b := by
      have := hs.1 (n - 2) (by omega)
      have h1 : (⟨n - 2 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1] at this; exact this
    let T : Finset (Step k) := Finset.univ.filter (fun t => ext s t ∈ no4Set (n + 1))
    have hT_sub : ∀ t ∈ T, t ≠ negStep a := by
      intro t ht
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, no4Set, IsNo4Fn] at ht
      have h1 := ht.1 (n - 1) (by omega)
      have h1' : ext s t ⟨n - 1 + 1, by omega⟩ = t := by simp [ext]; omega
      have h2' : ext s t ⟨n - 1, by omega⟩ = a := by
        simp [ext, a, show n - 1 < n by omega]
      rwa [h1', h2'] at h1
    have hend_ext : ∀ t : Step k,
        endState (by omega) (ext s t) =
          if t = a then 0 else if t = negStep b then 2 else 1 := by
      intro t
      unfold endState
      have h1 : ext s t ⟨n + 1 - 1, by omega⟩ = t := by simp [ext]
      have h2 : ext s t ⟨n + 1 - 2, by omega⟩ = a := by
        dsimp [ext, a]
        rw [dif_pos (by omega)]
        exact congrArg s (Fin.ext (by dsimp; omega))
      have h3 : ext s t ⟨n + 1 - 3, by omega⟩ = b := by
        dsimp [ext, b]
        rw [dif_pos (by omega)]
        exact congrArg s (Fin.ext (by dsimp; omega))
      have hn3 : 3 ≤ n + 1 := by omega
      simp only [h1, h2, dif_pos hn3, h3]
    have hwt_nonneg : ∀ i : Fin 3, 0 ≤ wt i := by
      intro i; fin_cases i <;> simp [wt, hv0_pos.le, hv2_pos.le, v1]
    have hT_card_all : (Finset.univ.erase (negStep a)).card = 2 * k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_step]
    by_cases hst0 : a = b
    · -- State 0 (straight: a = b)
      have hend_s : endState hn s = 0 := by simp [endState, a, b, hst0]
      rw [hend_s]
      have hsub : T ⊆ Finset.univ.erase (negStep a) := fun t ht =>
        Finset.mem_erase.mpr ⟨hT_sub t ht, Finset.mem_univ t⟩
      have hle_all : ∑ t ∈ T, wt (endState (by omega) (ext s t)) ≤
          ∑ t ∈ Finset.univ.erase (negStep a), wt (endState (by omega) (ext s t)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hwt_nonneg _)
      have ha_mem : a ∈ Finset.univ.erase (negStep a) :=
        Finset.mem_erase.mpr ⟨(negStep_ne_self a).symm, Finset.mem_univ a⟩
      rw [← Finset.add_sum_erase _ _ ha_mem] at hle_all
      have hrest : ∑ t ∈ (Finset.univ.erase (negStep a)).erase a,
          wt (endState (by omega) (ext s t)) = (2 * K - 2) * v1 := by
        have hcongr : ∀ t ∈ (Finset.univ.erase (negStep a)).erase a,
            wt (endState (by omega) (ext s t)) = v1 := by
          intro t ht
          have hta : t ≠ a := (Finset.mem_erase.mp ht).1
          have htna : t ≠ negStep a := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
          rw [hend_ext t, if_neg hta, ← hst0, if_neg htna]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
        have hcard : ((Finset.univ.erase (negStep a)).erase a).card = 2 * k - 2 := by
          rw [Finset.card_erase_of_mem ha_mem, hT_card_all]; omega
        rw [hcard]
        have h2k : (2 : ℕ) ≤ 2 * k := by omega
        rw [Nat.cast_sub h2k]; push_cast; rfl
      have ha_val : wt (endState (by omega) (ext s a)) = v0 := by
        rw [hend_ext a, if_pos rfl]
      rw [ha_val, hrest] at hle_all
      exact hle_all.trans hrow0
    · by_cases hst2 : ∃ h3 : 3 ≤ n, a = negStep (s ⟨n - 3, by omega⟩)
      · -- State 2 (U-turn: a = negStep (s (n-3)))
        obtain ⟨h3, ha3⟩ := hst2
        have hend_s : endState hn s = 2 := by
          unfold endState
          rw [if_neg hst0, dif_pos h3, if_pos ha3]
        rw [hend_s]
        have hT_no_nb : ∀ t ∈ T, t ≠ negStep b := by
          intro t ht htb
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, no4Set, IsNo4Fn] at ht
          have h4 := ht.2 (n - 3) (by omega)
          have e0 : ext s t ⟨n - 3, by omega⟩ = s ⟨n - 3, by omega⟩ := by
            simp [ext, show n - 3 < n by omega]
          have e1 : ext s t ⟨n - 3 + 1, by omega⟩ = b := by
            simp [ext, b, show n - 3 + 1 < n by omega]; congr 1; ext; dsimp; omega
          have e2 : ext s t ⟨n - 3 + 2, by omega⟩ = a := by
            simp [ext, a, show n - 3 + 2 < n by omega]; congr 1; ext; dsimp; omega
          have e3 : ext s t ⟨n - 3 + 3, by omega⟩ = t := by
            simp [ext]; omega
          rw [e0, e1, e2, e3, ha3, htb, stepVec_negStep, stepVec_negStep] at h4
          apply h4; abel
        have hna_nb : negStep b ≠ negStep a := fun h => hst0 (negStep_injective k h).symm
        let U := (Finset.univ.erase (negStep a)).erase (negStep b)
        have hsub : T ⊆ U := fun t ht =>
          Finset.mem_erase.mpr ⟨hT_no_nb t ht, Finset.mem_erase.mpr ⟨hT_sub t ht, Finset.mem_univ t⟩⟩
        have hle_all : ∑ t ∈ T, wt (endState (by omega) (ext s t)) ≤
            ∑ t ∈ U, wt (endState (by omega) (ext s t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hwt_nonneg _)
        have ha_mem : a ∈ U := Finset.mem_erase.mpr ⟨hab_ne,
          Finset.mem_erase.mpr ⟨(negStep_ne_self a).symm, Finset.mem_univ a⟩⟩
        rw [← Finset.add_sum_erase _ _ ha_mem] at hle_all
        have hrest : ∑ t ∈ U.erase a, wt (endState (by omega) (ext s t)) = (2 * K - 3) * v1 := by
          have hcongr : ∀ t ∈ U.erase a, wt (endState (by omega) (ext s t)) = v1 := by
            intro t ht
            have hta : t ≠ a := (Finset.mem_erase.mp ht).1
            have htnb : t ≠ negStep b := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            rw [hend_ext t, if_neg hta, if_neg htnb]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          have hnb_mem : negStep b ∈ Finset.univ.erase (negStep a) :=
            Finset.mem_erase.mpr ⟨hna_nb, Finset.mem_univ _⟩
          have hcard : (U.erase a).card = 2 * k - 3 := by
            rw [Finset.card_erase_of_mem ha_mem, Finset.card_erase_of_mem hnb_mem, hT_card_all]; omega
          rw [hcard]
          have h3k : (3 : ℕ) ≤ 2 * k := by omega
          rw [Nat.cast_sub h3k]; push_cast; rfl
        have ha_val : wt (endState (by omega) (ext s a)) = v0 := by
          rw [hend_ext a, if_pos rfl]
        rw [ha_val, hrest] at hle_all
        exact hle_all.trans hrow2
      · -- State 1 (normal turn)
        have hend_s : endState hn s = 1 := by
          unfold endState
          rw [if_neg hst0]
          split_ifs with h3 h3a
          · exact absurd ⟨h3, h3a⟩ hst2
          · rfl
          · rfl
        rw [hend_s]
        have hsub : T ⊆ Finset.univ.erase (negStep a) := fun t ht =>
          Finset.mem_erase.mpr ⟨hT_sub t ht, Finset.mem_univ t⟩
        have hle_all : ∑ t ∈ T, wt (endState (by omega) (ext s t)) ≤
            ∑ t ∈ Finset.univ.erase (negStep a), wt (endState (by omega) (ext s t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hwt_nonneg _)
        have hna_nb : negStep b ≠ negStep a := fun h => hst0 (negStep_injective k h).symm
        have ha_mem : a ∈ Finset.univ.erase (negStep a) :=
          Finset.mem_erase.mpr ⟨(negStep_ne_self a).symm, Finset.mem_univ a⟩
        have hnb_mem : negStep b ∈ (Finset.univ.erase (negStep a)).erase a :=
          Finset.mem_erase.mpr ⟨hab_ne.symm, Finset.mem_erase.mpr ⟨hna_nb, Finset.mem_univ _⟩⟩
        rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hnb_mem] at hle_all
        have hrest : ∑ t ∈ ((Finset.univ.erase (negStep a)).erase a).erase (negStep b),
            wt (endState (by omega) (ext s t)) = (2 * K - 3) * v1 := by
          have hcongr : ∀ t ∈ ((Finset.univ.erase (negStep a)).erase a).erase (negStep b),
              wt (endState (by omega) (ext s t)) = v1 := by
            intro t ht
            have htnb : t ≠ negStep b := (Finset.mem_erase.mp ht).1
            have hta : t ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
            rw [hend_ext t, if_neg hta, if_neg htnb]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
          have hcard : (((Finset.univ.erase (negStep a)).erase a).erase (negStep b)).card =
              2 * k - 3 := by
            rw [Finset.card_erase_of_mem hnb_mem, Finset.card_erase_of_mem ha_mem, hT_card_all]; omega
          rw [hcard]
          have h3k : (3 : ℕ) ≤ 2 * k := by omega
          rw [Nat.cast_sub h3k]; push_cast; rfl
        have ha_val : wt (endState (by omega) (ext s a)) = v0 := by
          rw [hend_ext a, if_pos rfl]
        have hnb_val : wt (endState (by omega) (ext s (negStep b))) = v2 := by
          rw [hend_ext (negStep b), if_neg hab_ne.symm, if_pos rfl]
        rw [ha_val, hnb_val, hrest] at hle_all
        have hsum_eq : v0 + (v2 + (2 * K - 3) * v1) = v0 + (2 * K - 3) * v1 + v2 := by ring
        rw [hsum_eq] at hle_all
        exact hle_all.trans hrow1
  have hWind : ∀ m : ℕ, W (m + 2) (by omega) ≤ lam ^ m * W 2 (by omega) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      calc W (m + 1 + 2) (by omega)
          ≤ lam * W (m + 2) (by omega) := hstepW (m + 2) (by omega)
        _ ≤ lam * (lam ^ m * W 2 (by omega)) := mul_le_mul_of_nonneg_left ih hlam_pos.le
        _ = lam ^ (m + 1) * W 2 (by omega) := by ring
  let cmin : ℝ := min v0 (min v1 v2)
  have hcmin_pos : 0 < cmin := lt_min hv0_pos (lt_min (by norm_num [v1]) hv2_pos)
  have hcmin_le : ∀ i : Fin 3, cmin ≤ wt i := by
    intro i; fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hW2_pos : 0 < W 2 (by omega) := by
    have hcard : 0 < (no4Set 2).card := by
      have hsub : sawFinset 2 k ⊆ no4Set 2 := fun s hs => by
        simp only [sawFinset, no4Set, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact isNo4Fn_of_isSAWFn hs
      have := f_pos 2 k (by omega)
      rw [f_eq_card_sawFinset] at this
      exact lt_of_lt_of_le this (Finset.card_le_card hsub)
    obtain ⟨s, hs⟩ := Finset.card_pos.mp hcard
    exact lt_of_lt_of_le (lt_of_lt_of_le hcmin_pos (hcmin_le (endState (by omega) s)))
      (Finset.single_le_sum (fun x _ => le_trans hcmin_pos.le (hcmin_le _)) hs)
  refine C_le_of_eventually_le (by omega) (div_pos hW2_pos (mul_pos hcmin_pos (pow_pos hlam_pos 2))) hlam_pos ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hsub : sawFinset n k ⊆ no4Set n := fun s hs => by
    simp only [sawFinset, no4Set, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact isNo4Fn_of_isSAWFn hs
  have hle1 : cmin * (f n k : ℝ) ≤ W n hn := by
    rw [f_eq_card_sawFinset]
    calc cmin * ((sawFinset n k).card : ℝ)
        ≤ cmin * ((no4Set n).card : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) hcmin_pos.le
      _ = ∑ _s ∈ no4Set n, cmin := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ W n hn := Finset.sum_le_sum (fun s _ => hcmin_le _)
  have hle2 : W n hn ≤ lam ^ (n - 2) * W 2 (by omega) := by
    have := hWind (n - 2)
    convert this using 2
    omega
  have hpow : lam ^ (n - 2) * lam ^ 2 = lam ^ n := by
    rw [← pow_add]; congr 1; omega
  have hle3 : (f n k : ℝ) ≤ W 2 (by omega) / (cmin * lam ^ 2) * lam ^ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hcmin_pos (pow_pos hlam_pos 2))]
    have h4 : cmin * (f n k : ℝ) * lam ^ 2 ≤ lam ^ (n - 2) * W 2 (by omega) * lam ^ 2 :=
      mul_le_mul_of_nonneg_right (hle1.trans hle2) (pow_nonneg hlam_pos.le 2)
    calc (f n k : ℝ) * (cmin * lam ^ 2) = cmin * (f n k : ℝ) * lam ^ 2 := by ring
      _ ≤ lam ^ (n - 2) * W 2 (by omega) * lam ^ 2 := h4
      _ = W 2 (by omega) * (lam ^ (n - 2) * lam ^ 2) := by ring
      _ = W 2 (by omega) * lam ^ n := by rw [hpow]
  exact hle3

/-! ### Section 4: Non-backtracking walks and last-visit loop erasure -/

noncomputable def nbSet (n k : ℕ) : Finset (List (Step k)) := by
  classical
  exact (Finset.univ : Finset (Fin n → Step k)).image List.ofFn |>.filter IsNBList

noncomputable def closedNBSet (n k : ℕ) : Finset (List (Step k)) := by
  classical
  exact (nbSet n k).filter (fun L => posOf L = 0)

noncomputable def nbCount (n k : ℕ) : ℕ := (nbSet n k).card

noncomputable def closedNBCount (n k : ℕ) : ℕ := (closedNBSet n k).card

lemma mem_nbSet_iff {n k : ℕ} {L : List (Step k)} :
    L ∈ nbSet n k ↔ L.length = n ∧ IsNBList L := by
  classical
  simp only [nbSet, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨s, rfl⟩, hnb⟩
    exact ⟨List.length_ofFn, hnb⟩
  · rintro ⟨hlen, hnb⟩
    subst hlen
    exact ⟨⟨fun i => L[i.val], List.ofFn_getElem⟩, hnb⟩

lemma mem_closedNBSet_iff {n k : ℕ} {L : List (Step k)} :
    L ∈ closedNBSet n k ↔ L.length = n ∧ IsNBList L ∧ posOf L = 0 := by
  classical
  simp only [closedNBSet, Finset.mem_filter, mem_nbSet_iff, and_assoc]

lemma nbCount_zero (k : ℕ) : nbCount 0 k = 1 := by
  classical
  have h : nbSet 0 k = {[]} := by
    ext L; simp only [mem_nbSet_iff, List.length_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ trivial⟩⟩
  simp [nbCount, h]

lemma nbCount_succ_eq (k : ℕ) (_hk : 1 ≤ k) :
    ∀ n : ℕ, 1 ≤ n → nbCount n k = 2 * k * (2 * k - 1) ^ (n - 1) := by
  classical
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have h : nbSet 1 k = (Finset.univ : Finset (Step k)).image (fun s => [s]) := by
        ext L
        simp only [mem_nbSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlen, _⟩
          cases L with
          | nil => simp at hlen
          | cons s t =>
            cases t with
            | nil => exact ⟨s, rfl⟩
            | cons _ _ => simp at hlen
        · rintro ⟨s, rfl⟩
          exact ⟨rfl, trivial⟩
      simp [nbCount, h, Finset.card_image_of_injective _ (fun a b h => List.cons.inj h |>.1)]
      ring
    | succ r =>
      have hih := ih (by omega)
      have hcard : (nbSet (r + 2) k).card = (2 * k - 1) * (nbSet (r + 1) k).card := by
        have hsum : (nbSet (r + 2) k).card =
            ∑ L ∈ nbSet (r + 1) k,
              ((Finset.univ : Finset (Step k)).filter (fun s => s :: L ∈ nbSet (r + 2) k)).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := List.tail) (s := nbSet (r + 2) k)
            (t := nbSet (r + 1) k)]
          · refine Finset.sum_congr rfl fun L hL => ?_
            rw [← Finset.card_eq_sum_ones]
            refine Finset.card_bij (fun L' _ => L'.head (by
              intro hnil; have := (mem_nbSet_iff.mp (Finset.mem_filter.mp ‹_›).1).1
              simp [hnil] at this)) ?_ ?_ ?_
            · intro L' hL'
              simp only [Finset.mem_filter] at hL' ⊢
              refine ⟨Finset.mem_univ _, ?_⟩
              cases L' with
              | nil => have := (mem_nbSet_iff.mp hL'.1).1; simp at this
              | cons s t =>
                simp only [List.tail_cons, List.head_cons] at hL' ⊢
                rw [← hL'.2]; exact hL'.1
            · intro L₁ hL₁ L₂ hL₂ hhd
              simp only [Finset.mem_filter] at hL₁ hL₂
              cases L₁ with
              | nil => have := (mem_nbSet_iff.mp hL₁.1).1; simp at this
              | cons s₁ t₁ =>
                cases L₂ with
                | nil => have := (mem_nbSet_iff.mp hL₂.1).1; simp at this
                | cons s₂ t₂ =>
                  simp only [List.tail_cons, List.head_cons] at hL₁ hL₂ hhd
                  rw [hhd, hL₁.2, hL₂.2]
            · intro s hs
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
              exact ⟨s :: L, ⟨hs, rfl⟩, rfl⟩
          · intro L' hL'
            obtain ⟨hlen, hnb⟩ := mem_nbSet_iff.mp hL'
            cases L' with
            | nil => simp at hlen
            | cons s t =>
              cases t with
              | nil => simp at hlen
              | cons s₂ t₂ =>
                exact mem_nbSet_iff.mpr ⟨by simpa using hlen, hnb.2⟩
        rw [hsum]
        have hconst : ∀ L ∈ nbSet (r + 1) k,
            ((Finset.univ : Finset (Step k)).filter (fun s => s :: L ∈ nbSet (r + 2) k)).card =
              2 * k - 1 := by
          intro L hL
          obtain ⟨hlen, hnb⟩ := mem_nbSet_iff.mp hL
          cases L with
          | nil => simp at hlen
          | cons s₀ rest =>
            have hfilt : (Finset.univ : Finset (Step k)).filter
                (fun s => s :: s₀ :: rest ∈ nbSet (r + 2) k) =
                Finset.univ.erase (negStep s₀) := by
              ext s
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
                and_true, mem_nbSet_iff, IsNBList, List.length_cons]
              simp only [List.length_cons] at hlen
              constructor
              · rintro ⟨_, hne, _⟩ h
                exact hne (by rw [h, negStep_negStep])
              · intro h
                refine ⟨by omega, ?_, hnb⟩
                intro h'
                exact h (by rw [h', negStep_negStep])
            rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, card_step]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      unfold nbCount at hih ⊢
      rw [hcard, hih]
      have hpow : (r + 2 - 1 : ℕ) = (r + 1 - 1) + 1 := by omega
      rw [hpow, pow_succ]
      ring

lemma isNBList_take {k : ℕ} {L : List (Step k)} (h : IsNBList L) (r : ℕ) :
    IsNBList (L.take r) := by
  rw [isNBList_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact h i (by omega)

lemma isNBList_drop {k : ℕ} {L : List (Step k)} (h : IsNBList L) (r : ℕ) :
    IsNBList (L.drop r) := by
  rw [isNBList_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_drop] at hi
  simp only [List.getElem_drop]
  have := h (r + i) (by omega)
  convert this using 2
  omega

/-- Reconstruct a walk from a spine `γ` and `γ.length + 1` excursions `excs`. -/
def recon {k : ℕ} : List (Step k) → List (List (Step k)) → List (Step k)
  | [], [E₀] => E₀
  | s :: γ, E₀ :: excs => E₀ ++ s :: recon γ excs
  | _, _ => []

/-- Last-visit loop erasure: returns `(γ, excs)` with `γ` self-avoiding, every `E ∈ excs` a
closed non-backtracking walk, `recon γ excs = L`, and `L.length = γ.length + ∑ |E|`. -/
lemma exists_loop_erasure {k : ℕ} : ∀ (L : List (Step k)), IsNBList L →
    ∃ (γ : List (Step k)) (excs : List (List (Step k))),
      excs.length = γ.length + 1 ∧
      (∀ E ∈ excs, IsNBList E ∧ posOf E = 0) ∧
      IsSAWFn (fun i : Fin γ.length => γ[i.val]) ∧
      recon γ excs = L ∧
      L.length = γ.length + (excs.map List.length).sum := by
  classical
  intro L
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | h n ih =>
    intro hnb
    -- Let `r` be the maximum index `≤ L.length` with `posOf (L.take r) = 0`.
    let S : Finset ℕ := (Finset.range (L.length + 1)).filter (fun r => posOf (L.take r) = 0)
    have h0S : 0 ∈ S := by simp [S]
    let r : ℕ := S.max' ⟨0, h0S⟩
    have hrS : r ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hr_le : r ≤ L.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hrS).1)
    have hr_pos0 : posOf (L.take r) = 0 := (Finset.mem_filter.mp hrS).2
    have hr_max : ∀ j ≤ L.length, r < j → posOf (L.take j) ≠ 0 := by
      intro j hj hlt h0
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), h0⟩
      exact (not_lt.mpr (Finset.le_max' S j hjS)) hlt
    let E₀ := L.take r
    let R := L.drop r
    have hE₀_nb : IsNBList E₀ := isNBList_take hnb r
    have hR_nb : IsNBList R := isNBList_drop hnb r
    have hsplit : E₀ ++ R = L := List.take_append_drop r L
    have hR_ne0 : ∀ j, 0 < j → j ≤ R.length → posOf (R.take j) ≠ 0 := by
      intro j hj hjle h0
      have htake : L.take (r + j) = E₀ ++ R.take j := by
        rw [← hsplit, List.take_append]
        have hlenE : E₀.length = r := List.length_take_of_le hr_le
        rw [List.take_of_length_le (by omega), hlenE, Nat.add_sub_cancel_left]
      have hpos : posOf (L.take (r + j)) = 0 := by
        rw [htake, posOf_append, hr_pos0, h0, zero_add]
      have hlenR : R.length = L.length - r := List.length_drop
      exact hr_max (r + j) (by omega) (by omega) hpos
    cases hR : R with
    | nil =>
      refine ⟨[], [E₀], rfl, ?_, ?_, ?_, ?_⟩
      · intro E hE
        simp only [List.mem_singleton] at hE
        subst hE; exact ⟨hE₀_nb, hr_pos0⟩
      · intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ _
        exact Fin.ext (by simp only [List.length_nil] at hi₁ hi₂; dsimp; omega)
      · simp [recon, ← hsplit, hR]
      · have hLE : L = E₀ := by rw [← hsplit, hR, List.append_nil]
        rw [← hlen, hLE]; simp
    | cons s R' =>
      have hR'_nb : IsNBList R' := by
        rw [hR] at hR_nb
        cases R' with
        | nil => trivial
        | cons _ _ => exact hR_nb.2
      have hR'_lt : R'.length < n := by
        have hlenR : R.length = L.length - r := List.length_drop
        rw [hR, List.length_cons] at hlenR
        omega
      obtain ⟨γ', excs', hex_len, hex_cl, hγ'_saw, hrecon', hlen'⟩ := ih R'.length hR'_lt R' rfl hR'_nb
      refine ⟨s :: γ', E₀ :: excs', by simp [hex_len], ?_, ?_, ?_, ?_⟩
      · intro E hE
        simp only [List.mem_cons] at hE
        rcases hE with rfl | hE'
        · exact ⟨hE₀_nb, hr_pos0⟩
        · exact hex_cl E hE'
      · -- Show `s :: γ'` is a SAW!
        -- First show every nonempty prefix of `s :: γ'` has the same `posOf` as some nonempty prefix of `R`!
        have hrecon_prefix : ∀ (γ₀ : List (Step k)) (ex₀ : List (List (Step k))),
            ex₀.length = γ₀.length + 1 → (∀ E ∈ ex₀, posOf E = 0) →
            ∀ m ≤ γ₀.length, ∃ t ≤ (recon γ₀ ex₀).length,
              posOf (γ₀.take m) = posOf ((recon γ₀ ex₀).take t) := by
          intro γ₀
          induction γ₀ with
          | nil =>
            intro ex₀ _ _ m hm
            simp only [List.length_nil] at hm
            have hm0 : m = 0 := by omega
            subst hm0
            exact ⟨0, Nat.zero_le _, by simp⟩
          | cons a γ₁ ihγ =>
            intro ex₀ hex₀ hcl₀ m hm
            cases ex₀ with
            | nil => simp at hex₀
            | cons E ex₁ =>
              cases m with
              | zero => exact ⟨0, Nat.zero_le _, by simp⟩
              | succ m' =>
                simp only [List.length_cons] at hm
                obtain ⟨t', ht'le, ht'eq⟩ := ihγ ex₁ (by simpa using hex₀)
                  (fun E' hE' => hcl₀ E' (List.mem_cons_of_mem _ hE')) m' (by omega)
                refine ⟨E.length + 1 + t', ?_, ?_⟩
                · simp only [recon, List.length_append, List.length_cons]; omega
                · simp only [recon, List.take_succ_cons, posOf_cons]
                  rw [List.take_append, List.take_of_length_le (by omega : E.length ≤ E.length + 1 + t')]
                  have hsub : E.length + 1 + t' - E.length = t' + 1 := by omega
                  rw [hsub, List.take_succ_cons, posOf_append, hcl₀ E List.mem_cons_self, zero_add,
                    posOf_cons, ht'eq]
        intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ heq
        have hfn : ∀ (L₀ : List (Step k)),
            List.ofFn (fun i : Fin L₀.length => L₀[i.val]) = L₀ := fun _ => List.ofFn_getElem
        unfold walkOfFn at heq
        rw [hfn] at heq
        rcases i₁ with _ | j₁ <;> rcases i₂ with _ | j₂
        · rfl
        · -- `0 = posOf ((s :: γ').take (j₂ + 1))` contradicts `hR_ne0`!
          exfalso
          simp only [List.take_zero, posOf_nil, List.take_succ_cons, posOf_cons] at heq
          obtain ⟨t', ht'le, ht'eq⟩ := hrecon_prefix γ' excs' hex_len
            (fun E hE => (hex_cl E hE).2) j₂ (by simp at hi₂; omega)
          rw [hrecon'] at ht'le ht'eq
          have hposR : posOf (R.take (t' + 1)) = 0 := by
            rw [hR, List.take_succ_cons, posOf_cons, ← ht'eq, ← heq]
          exact hR_ne0 (t' + 1) (by omega) (by rw [hR, List.length_cons]; omega) hposR
        · exfalso
          simp only [List.take_zero, posOf_nil, List.take_succ_cons, posOf_cons] at heq
          obtain ⟨t', ht'le, ht'eq⟩ := hrecon_prefix γ' excs' hex_len
            (fun E hE => (hex_cl E hE).2) j₁ (by simp at hi₁; omega)
          rw [hrecon'] at ht'le ht'eq
          have hposR : posOf (R.take (t' + 1)) = 0 := by
            rw [hR, List.take_succ_cons, posOf_cons, ← ht'eq, heq]
          exact hR_ne0 (t' + 1) (by omega) (by rw [hR, List.length_cons]; omega) hposR
        · -- Both positive: cancel `stepVec s` and use `hγ'_saw`!
          simp only [List.take_succ_cons, posOf_cons] at heq
          have heq' : posOf (γ'.take j₁) = posOf (γ'.take j₂) := add_left_cancel heq
          have h1 : walkOfFn (fun i : Fin γ'.length => γ'[i.val]) ⟨j₁, by simp at hi₁; omega⟩ =
              walkOfFn (fun i : Fin γ'.length => γ'[i.val]) ⟨j₂, by simp at hi₂; omega⟩ := by
            unfold walkOfFn; rw [hfn]; exact heq'
          have := congrArg Fin.val (hγ'_saw h1)
          exact Fin.ext (by dsimp at this ⊢; omega)
      · simp [recon, hrecon', ← hR, hsplit]
      · have hlenE : E₀.length = r := List.length_take_of_le hr_le
        have hlenR : R.length = L.length - r := List.length_drop
        rw [hR, List.length_cons] at hlenR
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        omega

/-- Fundamental loop-erasure generating-function inequality for finite partial sums. -/
lemma nb_sum_le_saw_mul_closed {k : ℕ} (N : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    let Q := ∑ l ∈ Finset.range (N + 1), (closedNBCount l k : ℝ) * x ^ l
    ∑ n ∈ Finset.range (N + 1), (nbCount n k : ℝ) * x ^ n ≤
      ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * x ^ m * Q ^ (m + 1) := by
  classical
  intro Q
  -- Work over the finite set `AllNB` of all NB walks of length `≤ N`.
  let AllNB : Finset (List (Step k)) := (Finset.range (N + 1)).biUnion (fun n => nbSet n k)
  have hLHS : ∑ n ∈ Finset.range (N + 1), (nbCount n k : ℝ) * x ^ n =
      ∑ L ∈ AllNB, x ^ L.length := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      have hcongr : ∀ L ∈ nbSet n k, x ^ L.length = x ^ n := fun L hL => by
        rw [(mem_nbSet_iff.mp hL).1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, nbCount]
    · intro n₁ _ n₂ _ hne
      refine Finset.disjoint_left.mpr fun L h1 h2 => hne ?_
      exact (mem_nbSet_iff.mp h1).1.symm.trans (mem_nbSet_iff.mp h2).1
  -- Define the target set `T` of pairs `(γ, excs)` with `γ` a SAW of length `m ≤ N` and
  -- `excs` a tuple of `m + 1` closed NB walks of length `≤ N`.
  let AllClosed : Finset (List (Step k)) := (Finset.range (N + 1)).biUnion (fun l => closedNBSet l k)
  have hQ_eq : Q = ∑ E ∈ AllClosed, x ^ E.length := by
    dsimp [Q]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun l _ => ?_
      have hcongr : ∀ E ∈ closedNBSet l k, x ^ E.length = x ^ l := fun E hE => by
        rw [(mem_closedNBSet_iff.mp hE).1]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, closedNBCount]
    · intro l₁ _ l₂ _ hne
      refine Finset.disjoint_left.mpr fun E h1 h2 => hne ?_
      exact (mem_closedNBSet_iff.mp h1).1.symm.trans (mem_closedNBSet_iff.mp h2).1
  let Piece (m : ℕ) : Finset ((Fin m → Step k) × (Fin (m + 1) → List (Step k))) :=
    sawFinset m k ×ˢ Fintype.piFinset (fun _ : Fin (m + 1) => AllClosed)
  let Target : Finset ((m : ℕ) × ((Fin m → Step k) × (Fin (m + 1) → List (Step k)))) :=
    (Finset.range (N + 1)).sigma Piece
  let wtT : ((m : ℕ) × ((Fin m → Step k) × (Fin (m + 1) → List (Step k)))) → ℝ :=
    fun p => x ^ p.1 * ∏ i : Fin (p.1 + 1), x ^ (p.2.2 i).length
  have hRHS : ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * x ^ m * Q ^ (m + 1) =
      ∑ p ∈ Target, wtT p := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp [Piece, wtT]
    rw [Finset.sum_product, f_eq_card_sawFinset]
    have hprod : ∑ g ∈ Fintype.piFinset (fun _ : Fin (m + 1) => AllClosed),
        ∏ i : Fin (m + 1), x ^ (g i).length = Q ^ (m + 1) := by
      rw [← Finset.prod_univ_sum (t := fun _ : Fin (m + 1) => AllClosed)
        (f := fun _ E => x ^ E.length)]
      simp [hQ_eq]
    simp_rw [← Finset.mul_sum, hprod, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hLHS, hRHS]
  -- Choose the loop erasure map `φ : AllNB → Target` and verify injectivity & weight preservation!
  have hex : ∀ L ∈ AllNB, ∃ p ∈ Target,
      recon (List.ofFn p.2.1) (List.ofFn p.2.2) = L ∧ x ^ L.length = wtT p := by
    intro L hL
    obtain ⟨n, hn, hLn⟩ := Finset.mem_biUnion.mp hL
    have hn_le : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    obtain ⟨hlen, hnb⟩ := mem_nbSet_iff.mp hLn
    obtain ⟨γ, excs, hex_len, hex_cl, hγ_saw, hrecon, hlen_sum⟩ := exists_loop_erasure L hnb
    let m := γ.length
    have hm_le : m ≤ N := by omega
    let s : Fin m → Step k := fun i => γ[i.val]
    let g : Fin (m + 1) → List (Step k) := fun i => excs[i.val]'(hex_len.symm ▸ i.isLt)
    refine ⟨⟨m, (s, g)⟩, ?_, ?_, ?_⟩
    · refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm_le), ?_⟩
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · simp only [sawFinset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hγ_saw
      · refine Fintype.mem_piFinset.mpr fun i => ?_
        have hmem : g i ∈ excs := List.getElem_mem _
        have hcl := hex_cl (g i) hmem
        have hgle : (g i).length ≤ N := by
          have h1 : (g i).length ≤ (excs.map List.length).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hmem)
          omega
        exact Finset.mem_biUnion.mpr ⟨(g i).length,
          Finset.mem_range.mpr (Nat.lt_succ_of_le hgle),
          mem_closedNBSet_iff.mpr ⟨rfl, hcl.1, hcl.2⟩⟩
    · have hs_eq : List.ofFn s = γ := List.ofFn_getElem
      have hg_eq : List.ofFn g = excs := by
        refine List.ext_getElem (by simp [hex_len, m]) ?_
        intro i hi1 hi2
        rw [List.getElem_ofFn]
      rw [hs_eq, hg_eq]; exact hrecon
    · dsimp [wtT]
      have hprod_pow : ∏ i : Fin (m + 1), x ^ (g i).length =
          x ^ (∑ i : Fin (m + 1), (g i).length) := by
        rw [Finset.prod_pow_eq_pow_sum]
      have hsum_eq : ∑ i : Fin (m + 1), (g i).length = (excs.map List.length).sum := by
        have hg_eq : List.ofFn g = excs := by
          refine List.ext_getElem (by simp [hex_len, m]) ?_
          intro i hi1 hi2; rw [List.getElem_ofFn]
        rw [← hg_eq, List.map_ofFn, List.sum_ofFn]; rfl
      rw [hprod_pow, hsum_eq, ← pow_add, hlen_sum]
  choose φ hφ_mem hφ_rec hφ_wt using hex
  have hφ_inj : ∀ L₁ (h₁ : L₁ ∈ AllNB) L₂ (h₂ : L₂ ∈ AllNB),
      φ L₁ h₁ = φ L₂ h₂ → L₁ = L₂ := by
    intro L₁ h₁ L₂ h₂ heq
    rw [← hφ_rec L₁ h₁, ← hφ_rec L₂ h₂, heq]
  have hsum_le : ∑ L ∈ AllNB.attach, x ^ L.1.length ≤ ∑ p ∈ Target, wtT p := by
    have himg : ∑ L ∈ AllNB.attach, x ^ L.1.length =
        ∑ p ∈ AllNB.attach.image (fun L => φ L.1 L.2), wtT p := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun L _ => hφ_wt L.1 L.2
      · intro a _ b _ hab
        exact Subtype.ext (hφ_inj a.1 a.2 b.1 b.2 hab)
    rw [himg]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro p hp
      obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hp
      exact hφ_mem L.1 L.2
    · intro p _ _
      dsimp [wtT]
      exact mul_nonneg (pow_nonneg hx _) (Finset.prod_nonneg fun _ _ => pow_nonneg hx _)
  rwa [Finset.sum_attach (s := AllNB) (f := fun L => x ^ L.length)] at hsum_le

/-! ### Section 5: Fourier representation of `closedNBCount` and Watson's integral `I_k` -/

noncomputable def eStep {k : ℕ} (θ : Fin k → ℝ) (s : Step k) : ℂ :=
  Complex.exp (Complex.I * (if s.2 then (θ s.1 : ℂ) else -(θ s.1 : ℂ)))

noncomputable def eWalk {k : ℕ} (θ : Fin k → ℝ) (L : List (Step k)) : ℂ :=
  (L.map (eStep θ)).prod

lemma eStep_negStep {k : ℕ} (θ : Fin k → ℝ) (s : Step k) :
    eStep θ s * eStep θ (negStep s) = 1 := by
  rcases s with ⟨j, b⟩
  cases b <;> simp [eStep, negStep, ← Complex.exp_add]

lemma sum_eStep {k : ℕ} (θ : Fin k → ℝ) :
    (∑ s : Step k, eStep θ s) = ((∑ j : Fin k, 2 * Real.cos (θ j) : ℝ) : ℂ) := by
  rw [Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [eStep, ↓reduceIte, Bool.false_eq_true]
  rw [Complex.cos]
  have h1 : (θ j : ℂ) * Complex.I = Complex.I * (θ j : ℂ) := by ring
  have h2 : -(θ j : ℂ) * Complex.I = Complex.I * -(θ j : ℂ) := by ring
  rw [h1, h2]; ring

lemma eWalk_eq_prod_coord {k : ℕ} (θ : Fin k → ℝ) (L : List (Step k)) :
    eWalk θ L = ∏ j : Fin k, Complex.exp (Complex.I * ((posOf L j : ℤ) : ℂ) * (θ j : ℂ)) := by
  induction L with
  | nil => simp [eWalk, posOf]
  | cons s rest ih =>
    simp only [eWalk, List.map_cons, List.prod_cons, posOf_cons] at ih ⊢
    rw [ih]
    have hstep : eStep θ s = ∏ j : Fin k, Complex.exp (Complex.I * ((stepVec s j : ℤ) : ℂ) * (θ j : ℂ)) := by
      rw [Finset.prod_eq_single s.1]
      · rcases s with ⟨j, b⟩
        cases b <;> simp [eStep, stepVec]
      · intro j _ hj; simp [stepVec, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hstep, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← Complex.exp_add]
    congr 1
    simp only [Pi.add_apply, Int.cast_add]
    ring

noncomputable def A_nb (n k : ℕ) (θ : Fin k → ℝ) : ℂ :=
  ∑ L ∈ nbSet n k, eWalk θ L

noncomputable def gCos (k : ℕ) (θ : Fin k → ℝ) : ℝ :=
  ∑ j : Fin k, 2 * Real.cos (θ j)

lemma A_nb_zero (k : ℕ) (θ : Fin k → ℝ) : A_nb 0 k θ = 1 := by
  classical
  have h : nbSet 0 k = {[]} := by
    ext L; simp only [mem_nbSet_iff, List.length_eq_zero_iff, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ trivial⟩⟩
  simp [A_nb, h, eWalk]

lemma A_nb_one (k : ℕ) (θ : Fin k → ℝ) : A_nb 1 k θ = (gCos k θ : ℂ) := by
  classical
  have h : nbSet 1 k = (Finset.univ : Finset (Step k)).image (fun s => [s]) := by
    ext L
    simp only [mem_nbSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlen, _⟩
      cases L with
      | nil => simp at hlen
      | cons s t =>
        cases t with
        | nil => exact ⟨s, rfl⟩
        | cons _ _ => simp at hlen
    · rintro ⟨s, rfl⟩; exact ⟨rfl, trivial⟩
  rw [A_nb, h, Finset.sum_image (fun a _ b _ hab => (List.cons.inj hab).1)]
  simp only [eWalk, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  exact sum_eStep θ

lemma A_nb_two (k : ℕ) (θ : Fin k → ℝ) : A_nb 2 k θ = (gCos k θ : ℂ) ^ 2 - (2 * k : ℂ) := by
  classical
  let pairs : Finset (Step k × Step k) := Finset.univ.filter (fun p => p.2 ≠ negStep p.1)
  have hset : nbSet 2 k = pairs.image (fun p => [p.1, p.2]) := by
    ext L
    simp only [mem_nbSet_iff, Finset.mem_image, pairs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlen, hnb⟩
      cases L with
      | nil => simp at hlen
      | cons a rest =>
        cases rest with
        | nil => simp at hlen
        | cons b tail =>
          cases tail with
          | nil => exact ⟨(a, b), hnb.1, rfl⟩
          | cons _ _ => simp at hlen
    · rintro ⟨⟨a, b⟩, hne, rfl⟩
      exact ⟨rfl, hne, trivial⟩
  rw [A_nb, hset, Finset.sum_image]
  · have hsum : ∑ p ∈ pairs, eWalk θ [p.1, p.2] =
        (∑ p : Step k × Step k, eStep θ p.1 * eStep θ p.2) -
        ∑ s : Step k, eStep θ s * eStep θ (negStep s) := by
      have hpart : (Finset.univ : Finset (Step k × Step k)) =
          pairs ∪ Finset.univ.image (fun s : Step k => (s, negStep s)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_univ, Finset.mem_union, pairs, Finset.mem_filter, true_and,
          Finset.mem_image, Prod.mk.injEq, true_iff]
        by_cases h : b = negStep a
        · right; exact ⟨a, rfl, h.symm⟩
        · left; exact h
      have hdisj : Disjoint pairs (Finset.univ.image (fun s : Step k => (s, negStep s))) := by
        refine Finset.disjoint_left.mpr fun ⟨a, b⟩ h1 h2 => ?_
        simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h2
        obtain ⟨s, rfl, rfl⟩ := h2
        exact h1 rfl
      have hall := Finset.sum_union hdisj (f := fun p : Step k × Step k => eStep θ p.1 * eStep θ p.2)
      rw [← hpart] at hall
      rw [Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj hab).1)] at hall
      have hcongr : ∀ p ∈ pairs, eWalk θ [p.1, p.2] = eStep θ p.1 * eStep θ p.2 := fun p _ => by
        simp [eWalk]
      rw [Finset.sum_congr rfl hcongr]
      exact eq_sub_of_add_eq hall.symm
    rw [hsum]
    have h1 : (∑ p : Step k × Step k, eStep θ p.1 * eStep θ p.2) = (gCos k θ : ℂ) ^ 2 := by
      rw [Fintype.sum_prod_type, sq]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_eStep θ]; rfl
    have h2 : ∑ s : Step k, eStep θ s * eStep θ (negStep s) = (2 * k : ℂ) := by
      simp_rw [eStep_negStep]
      rw [Finset.sum_const, Finset.card_univ, card_step]
      simp
    rw [h1, h2]
  · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2

lemma A_nb_rec {k : ℕ} (_hk : 1 ≤ k) (n : ℕ) (hn : 1 ≤ n) (θ : Fin k → ℝ) :
    A_nb (n + 2) k θ + ((2 * k - 1 : ℕ) : ℂ) * A_nb n k θ = (gCos k θ : ℂ) * A_nb (n + 1) k θ := by
  classical
  -- Split `Step k × nbSet (n + 1) k` into valid extensions (`nbSet (n + 2) k`) and backtracks!
  have hprod : (gCos k θ : ℂ) * A_nb (n + 1) k θ =
      ∑ p ∈ (Finset.univ : Finset (Step k)) ×ˢ nbSet (n + 1) k, eStep θ p.1 * eWalk θ p.2 := by
    unfold gCos
    rw [← sum_eStep θ, A_nb, Finset.sum_mul_sum, Finset.sum_product]
  rw [hprod]
  let S := (Finset.univ : Finset (Step k)) ×ˢ nbSet (n + 1) k
  let good := S.filter (fun p => p.1 :: p.2 ∈ nbSet (n + 2) k)
  let bad := S.filter (fun p => p.1 :: p.2 ∉ nbSet (n + 2) k)
  have hsplit : ∑ p ∈ S, eStep θ p.1 * eWalk θ p.2 =
      (∑ p ∈ good, eStep θ p.1 * eWalk θ p.2) + ∑ p ∈ bad, eStep θ p.1 * eWalk θ p.2 :=
    (Finset.sum_filter_add_sum_filter_not S _ _).symm
  rw [hsplit]
  congr 1
  · -- `good` bijects with `nbSet (n + 2) k` via `(s, L) ↦ s :: L`
    unfold A_nb
    refine (Finset.sum_bij (fun p _ => p.1 :: p.2) ?_ ?_ ?_ ?_).symm
    · intro p hp; exact (Finset.mem_filter.mp hp).2
    · intro p₁ _ p₂ _ h
      have := List.cons.inj h
      exact Prod.ext this.1 this.2
    · intro L hL
      obtain ⟨hlen, hnb⟩ := mem_nbSet_iff.mp hL
      cases L with
      | nil => simp at hlen
      | cons s rest =>
        refine ⟨(s, rest), ?_, rfl⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, hL⟩
        cases rest with
        | nil => simp at hlen
        | cons _ _ => exact mem_nbSet_iff.mpr ⟨by simpa using hlen, hnb.2⟩
    · intro p _; simp [eWalk]
  · -- `bad` consists of `(negStep s, s :: L')` with `L' ∈ nbSet n k` and `s ≠ negStep (L'.head)`!
    have hbad_sum : ∑ p ∈ bad, eStep θ p.1 * eWalk θ p.2 =
        ∑ L' ∈ nbSet n k,
          ∑ s ∈ (Finset.univ : Finset (Step k)).filter (fun s => s :: L' ∈ nbSet (n + 1) k),
            eWalk θ L' := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Step k × List (Step k) => p.2.tail)
        (s := bad) (t := nbSet n k)]
      · refine Finset.sum_congr rfl fun L' hL' => ?_
        refine Finset.sum_bij (fun p hp => p.2.head (by
          intro hnil
          have := (mem_nbSet_iff.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2).1
          simp [hnil] at this)) ?_ ?_ ?_ ?_
        · intro ⟨t, L⟩ hp
          simp only [Finset.mem_filter, bad, S, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          cases L with
          | nil => have := (mem_nbSet_iff.mp hp.1.1).1; simp at this
          | cons s rest =>
            simp only [List.tail_cons, List.head_cons] at hp ⊢
            rw [← hp.2]; exact hp.1.1
        · intro ⟨t₁, L₁⟩ hp₁ ⟨t₂, L₂⟩ hp₂ hhd
          simp only [Finset.mem_filter, bad, S, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
          cases L₁ with
          | nil => have := (mem_nbSet_iff.mp hp₁.1.1).1; simp at this
          | cons s₁ rest₁ =>
            cases L₂ with
            | nil => have := (mem_nbSet_iff.mp hp₂.1.1).1; simp at this
            | cons s₂ rest₂ =>
              simp only [List.tail_cons, List.head_cons] at hp₁ hp₂ hhd
              have ht₁ : t₁ = negStep s₁ := by
                by_contra hne
                apply hp₁.1.2
                obtain ⟨hl, hnb⟩ := mem_nbSet_iff.mp hp₁.1.1
                exact mem_nbSet_iff.mpr ⟨by simp [hl], fun h => hne (by rw [h, negStep_negStep]), hnb⟩
              have ht₂ : t₂ = negStep s₂ := by
                by_contra hne
                apply hp₂.1.2
                obtain ⟨hl, hnb⟩ := mem_nbSet_iff.mp hp₂.1.1
                exact mem_nbSet_iff.mpr ⟨by simp [hl], fun h => hne (by rw [h, negStep_negStep]), hnb⟩
              rw [ht₁, ht₂, hhd, hp₁.2, hp₂.2]
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
          refine ⟨(negStep s, s :: L'), ?_, rfl⟩
          simp only [Finset.mem_filter, bad, S, Finset.mem_product, Finset.mem_univ, true_and,
            List.tail_cons, and_true]
          refine ⟨hs, ?_⟩
          intro hgood
          have := (mem_nbSet_iff.mp hgood).2.1
          exact this (negStep_negStep s).symm
        · intro ⟨t, L⟩ hp
          simp only [Finset.mem_filter, bad, S, Finset.mem_product, Finset.mem_univ, true_and] at hp
          cases L with
          | nil => have := (mem_nbSet_iff.mp hp.1.1).1; simp at this
          | cons s rest =>
            simp only [List.tail_cons] at hp
            have ht : t = negStep s := by
              by_contra hne
              apply hp.1.2
              obtain ⟨hl, hnb⟩ := mem_nbSet_iff.mp hp.1.1
              exact mem_nbSet_iff.mpr ⟨by simp [hl], fun h => hne (by rw [h, negStep_negStep]), hnb⟩
            rw [ht, ← hp.2]
            simp only [eWalk, List.map_cons, List.prod_cons, ← mul_assoc]
            rw [mul_comm (eStep θ (negStep s)), eStep_negStep, one_mul]
      · intro ⟨t, L⟩ hp
        have hL := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
        obtain ⟨hlen, hnb⟩ := mem_nbSet_iff.mp hL
        cases L with
        | nil => simp at hlen
        | cons s rest =>
          cases rest with
          | nil => simp at hlen; omega
          | cons _ _ => exact mem_nbSet_iff.mpr ⟨by simpa using hlen, hnb.2⟩
    rw [hbad_sum, A_nb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun L' hL' => ?_
    obtain ⟨hlen, hnb⟩ := mem_nbSet_iff.mp hL'
    cases L' with
    | nil => simp at hlen; omega
    | cons s₀ rest =>
      have hfilt : (Finset.univ : Finset (Step k)).filter
          (fun s => s :: s₀ :: rest ∈ nbSet (n + 1) k) =
          Finset.univ.erase (negStep s₀) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_true, mem_nbSet_iff, IsNBList, List.length_cons]
        simp only [List.length_cons] at hlen
        constructor
        · rintro ⟨_, hne, _⟩ h; exact hne (by rw [h, negStep_negStep])
        · intro h; refine ⟨by omega, fun h' => h (by rw [h', negStep_negStep]), hnb⟩
      rw [hfilt, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, card_step, nsmul_eq_mul]

/-- Exact finite telescoping identity for `∑_{n=0}^N A_nb n k θ * x^n`. -/
lemma sum_A_nb_telescope {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (hN : 2 ≤ N) (θ : Fin k → ℝ) (x : ℝ) :
    let q : ℂ := ((2 * k - 1 : ℕ) : ℂ)
    let xc : ℂ := (x : ℂ)
    (1 - (gCos k θ : ℂ) * xc + q * xc ^ 2) *
      (∑ n ∈ Finset.range (N + 1), A_nb n k θ * xc ^ n) =
      (1 - xc ^ 2) - A_nb (N + 1) k θ * xc ^ (N + 1) + q * A_nb N k θ * xc ^ (N + 2) := by
  intro q xc
  induction N, hN using Nat.le_induction with
  | base =>
    have hA0 := A_nb_zero k θ
    have hA1 := A_nb_one k θ
    have hA2 := A_nb_two k θ
    have hA3 := A_nb_rec hk 1 le_rfl θ
    have hq2k : q + 1 = (2 * k : ℂ) := by
      dsimp [q]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [show (1 + 2 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl, hA1, hA2] at hA3
    rw [show (2 + 1 : ℕ) = 3 from rfl, hA0, hA1, hA2]
    linear_combination xc ^ 3 * hA3 + xc ^ 2 * hq2k
  | succ m hm ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hrec := A_nb_rec hk m (by omega) θ
    change A_nb (m + 1 + 1) k θ + q * A_nb m k θ = (gCos k θ : ℂ) * A_nb (m + 1) k θ at hrec
    linear_combination xc ^ (m + 2) * hrec

lemma norm_A_nb_le {k : ℕ} (_hk : 1 ≤ k) (n : ℕ) (θ : Fin k → ℝ) :
    ‖A_nb n k θ‖ ≤ (nbCount n k : ℝ) := by
  have hnorm1 : ∀ L : List (Step k), ‖eWalk θ L‖ = 1 := fun L => by
    induction L with
    | nil => simp [eWalk]
    | cons s rest ih =>
      simp only [eWalk, List.map_cons, List.prod_cons, norm_mul] at ih ⊢
      rw [ih, mul_one]
      rcases s with ⟨j, b⟩
      cases b <;> simp [eStep, Complex.norm_exp]
  calc ‖A_nb n k θ‖
      ≤ ∑ L ∈ nbSet n k, ‖eWalk θ L‖ := norm_sum_le _ _
    _ = ∑ _L ∈ nbSet n k, (1 : ℝ) := Finset.sum_congr rfl fun L _ => hnorm1 L
    _ = (nbCount n k : ℝ) := by simp [nbCount]

/-- Normalized uniform probability measure on `[-π, π]`. -/
noncomputable def μ1 : Measure ℝ :=
  (ENNReal.ofReal (1 / (2 * Real.pi))) • (volume.restrict (Set.Icc (-Real.pi) Real.pi))

instance : IsProbabilityMeasure μ1 := by
  constructor
  simp only [μ1, Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, smul_eq_mul]
  rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, ← ENNReal.ofReal_mul (by positivity)]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [one_div_mul_cancel (by positivity), ENNReal.ofReal_one]

/-- Normalized uniform probability measure on `[-π, π]^k`. -/
noncomputable def μk (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ : Fin k => μ1)

instance (k : ℕ) : IsProbabilityMeasure (μk k) := by
  unfold μk; infer_instance

lemma integral_μ1_eq (f : ℝ → ℝ) :
    ∫ t, f t ∂μ1 = (1 / (2 * Real.pi)) * ∫ t in Set.Icc (-Real.pi) Real.pi, f t := by
  rw [μ1, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

lemma integral_μ1_complex_eq (f : ℝ → ℂ) :
    ∫ t, f t ∂μ1 = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in Set.Icc (-Real.pi) Real.pi, f t := by
  rw [μ1, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]

lemma integral_exp_int_μ1 (m : ℤ) :
    ∫ t, Complex.exp (Complex.I * (m : ℂ) * (t : ℂ)) ∂μ1 = if m = 0 then 1 else 0 := by
  rw [integral_μ1_complex_eq, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      ↓reduceIte, Complex.real_smul]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    push_cast
    field_simp [hpi]
    ring
  · rw [if_neg hm]
    have hne : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) / (Complex.I * (m : ℂ)))
          (Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (m : ℂ))
      have h2 := (Complex.hasDerivAt_exp _).comp t h1
      simpa [mul_div_cancel_right₀ _ hne] using h2.div_const (Complex.I * (m : ℂ))
    have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have heq : Complex.exp (Complex.I * (m : ℂ) * (Real.pi : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨m, ?_⟩
      push_cast; ring
    rw [heq, sub_self, mul_zero]

lemma integral_eWalk_μk {k : ℕ} (L : List (Step k)) :
    ∫ θ, eWalk θ L ∂(μk k) = if posOf L = 0 then 1 else 0 := by
  simp_rw [eWalk_eq_prod_coord]
  rw [μk, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (j : Fin k) (t : ℝ) => Complex.exp (Complex.I * ((posOf L j : ℤ) : ℂ) * (t : ℂ)))]
  simp_rw [integral_exp_int_μ1]
  by_cases h0 : posOf L = 0
  · rw [if_pos h0]
    exact Finset.prod_eq_one fun j _ => by simp [h0]
  · rw [if_neg h0]
    have hex : ∃ j : Fin k, posOf L j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact h0 (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma integral_A_nb_μk (n k : ℕ) :
    ∫ θ, A_nb n k θ ∂(μk k) = (closedNBCount n k : ℂ) := by
  classical
  unfold A_nb
  rw [MeasureTheory.integral_finsetSum]
  · simp_rw [integral_eWalk_μk]
    rw [Finset.sum_boole]
    rfl
  · intro L _
    have hcont : Continuous (fun θ : Fin k → ℝ => eWalk θ L) := by
      simp_rw [eWalk_eq_prod_coord]
      exact continuous_finsetProd _ fun j _ =>
        Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_apply j)))
    have hbdd : ∀ θ, ‖eWalk θ L‖ ≤ 1 := fun θ => by
      simp only [eWalk_eq_prod_coord, norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => by
        rw [show Complex.I * ((posOf L j : ℤ) : ℂ) * (θ j : ℂ) =
          (((posOf L j : ℤ) * θ j : ℝ) : ℂ) * Complex.I by push_cast; ring]
        rw [Complex.norm_exp_ofReal_mul_I]
    exact Integrable.of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall hbdd)

/-! ### Section 6: Bounding Watson's integral `I_k` via `I_0(u) ≤ exp(u^2 / 4)` -/

noncomputable def I0 (u : ℝ) : ℝ := ∫ t, Real.exp (u * Real.cos t) ∂μ1

lemma I0_nonneg (u : ℝ) : 0 ≤ I0 u :=
  integral_nonneg fun _ => (Real.exp_pos _).le

lemma integrable_exp_cos (u : ℝ) : Integrable (fun t => Real.exp (u * Real.cos t)) μ1 := by
  have hcont : Continuous (fun t => Real.exp (u * Real.cos t)) :=
    Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)
  exact Integrable.of_bound hcont.aestronglyMeasurable (Real.exp |u|)
    (Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one t))))

lemma integral_cos_pow_odd (r : ℕ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, (Real.cos t) ^ (2 * r + 1) = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (f := fun t => Real.cos t ^ (2 * r + 1)) (μ := volume) (a := -Real.pi) (b := 0) (c := Real.pi)
    ((Real.continuous_cos.pow (2 * r + 1)).intervalIntegrable _ _)
    ((Real.continuous_cos.pow (2 * r + 1)).intervalIntegrable _ _)).symm
  rw [hsplit]
  -- On `[-π, 0]`, substitute `t = -s`; wait: `cos(-s) = cos s`! Instead split `[0, π]` at `π/2`!
  have hneg : ∫ t in (-Real.pi)..0, Real.cos t ^ (2 * r + 1) =
      ∫ t in (0 : ℝ)..Real.pi, Real.cos t ^ (2 * r + 1) := by
    have := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (f := fun t => Real.cos t ^ (2 * r + 1))
    simpa [Real.cos_neg] using this.symm
  rw [hneg]
  have hzero : ∫ t in (0 : ℝ)..Real.pi, Real.cos t ^ (2 * r + 1) = 0 := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun t => Real.cos t ^ (2 * r + 1)) Real.pi (a := 0) (b := Real.pi)
    simp only [sub_zero, sub_self, Real.cos_pi_sub, Odd.neg_pow (odd_two_mul_add_one r),
      intervalIntegral.integral_neg] at hcomp
    linarith
  rw [hzero, add_zero]

lemma integral_cos_pow_even (r : ℕ) :
    ∫ t, (Real.cos t) ^ (2 * r) ∂μ1 = ((2 * r).factorial : ℝ) / (4 ^ r * (r.factorial : ℝ) ^ 2) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [integral_μ1_eq] at ih ⊢
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at ih ⊢
    let m := 2 * r + 1
    have hibp : ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ (m + 1) =
        (m : ℝ) * ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ (m - 1) * Real.sin t ^ 2 := by
      have hu : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
          HasDerivAt (fun x => Real.cos x ^ m) (-((m : ℝ) * Real.cos t ^ (m - 1) * Real.sin t)) t := by
        intro t _
        have h := (Real.hasDerivAt_cos t).pow m
        have hder : (m : ℝ) * Real.cos t ^ (m - 1) * -Real.sin t =
            -((m : ℝ) * Real.cos t ^ (m - 1) * Real.sin t) := by ring
        rwa [hder] at h
      have hv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi, HasDerivAt Real.sin (Real.cos t) t :=
        fun t _ => Real.hasDerivAt_sin t
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
        (((continuous_const.mul (Real.continuous_cos.pow _)).mul Real.continuous_sin).neg.intervalIntegrable _ _)
        (Real.continuous_cos.intervalIntegrable _ _)
      simp only [Real.sin_pi, Real.sin_neg, neg_zero, mul_zero, sub_self, zero_sub] at h1
      have hpow : ∀ t, Real.cos t ^ (m + 1) = Real.cos t ^ m * Real.cos t := fun t => pow_succ _ m
      simp_rw [hpow]
      rw [h1]
      have hneg : ∀ t, -((m : ℝ) * Real.cos t ^ (m - 1) * Real.sin t) * Real.sin t =
          -((m : ℝ) * (Real.cos t ^ (m - 1) * Real.sin t ^ 2)) := fun t => by ring
      simp_rw [hneg]
      rw [intervalIntegral.integral_neg, neg_neg, intervalIntegral.integral_const_mul]
    have hsplit : ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ (m - 1) * Real.sin t ^ 2 =
        (∫ t in (-Real.pi)..Real.pi, Real.cos t ^ (m - 1)) -
        ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ (m + 1) := by
      have hsub : ∀ t, Real.cos t ^ (m - 1) * Real.sin t ^ 2 =
          Real.cos t ^ (m - 1) - Real.cos t ^ (m + 1) := by
        intro t
        rw [Real.sin_sq]
        have : m + 1 = (m - 1) + 2 := by omega
        rw [this, pow_add]; ring
      simp_rw [hsub]
      exact intervalIntegral.integral_sub
        ((Real.continuous_cos.pow _).intervalIntegrable _ _)
        ((Real.continuous_cos.pow _).intervalIntegrable _ _)
    have hrec : ((2 * r + 2 : ℕ) : ℝ) * ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ (2 * (r + 1)) =
        ((2 * r + 1 : ℕ) : ℝ) * ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ (2 * r) := by
      have hm1 : m + 1 = 2 * (r + 1) := by omega
      have hm2 : m - 1 = 2 * r := by omega
      rw [hm1, hm2] at hibp hsplit
      dsimp [m] at hibp
      push_cast at hibp ⊢
      nlinarith
    have hpos2r2 : (0 : ℝ) < ((2 * r + 2 : ℕ) : ℝ) := by positivity
    have hdiv : (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ (2 * (r + 1)) =
        ((2 * r + 1 : ℕ) : ℝ) / ((2 * r + 2 : ℕ) : ℝ) *
        ((1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, Real.cos t ^ (2 * r)) := by
      field_simp [hpos2r2.ne']
      linarith
    rw [hdiv, ih]
    have hfac1 : ((2 * (r + 1)).factorial : ℝ) =
        ((2 * r + 2 : ℕ) : ℝ) * ((2 * r + 1 : ℕ) : ℝ) * ((2 * r).factorial : ℝ) := by
      have : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac2 : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac1, hfac2, pow_succ]
    have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hrf : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    have h2r2 : ((2 * r + 2 : ℕ) : ℝ) = 2 * ((r + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h2r2]
    field_simp [hr1, hrf]
    ring

lemma I0_le_exp_sq_div_four (u : ℝ) : I0 u ≤ Real.exp (u ^ 2 / 4) := by
  -- Expand `exp(u * cos t) = ∑' m, (u * cos t)^m / m!` and integrate term-by-term!
  have hsum : ∀ t : ℝ, HasSum (fun m : ℕ => (u * Real.cos t) ^ m / (m.factorial : ℝ))
      (Real.exp (u * Real.cos t)) := by
    intro t
    have h := NormedSpace.expSeries_div_hasSum_exp (u * Real.cos t)
    simpa [Real.exp_eq_exp_ℝ] using h
  have hint_tsum : I0 u = ∑' m : ℕ, ∫ t, (u * Real.cos t) ^ m / (m.factorial : ℝ) ∂μ1 := by
    unfold I0
    have heq : (fun t => Real.exp (u * Real.cos t)) =
        fun t => ∑' m : ℕ, (u * Real.cos t) ^ m / (m.factorial : ℝ) :=
      funext fun t => (hsum t).tsum_eq.symm
    rw [heq, MeasureTheory.integral_tsum_of_summable_integral_norm]
    · intro m
      exact ((Real.continuous_cos.const_mul u).pow m |>.div_const _).aestronglyMeasurable |>
        fun hm => Integrable.of_bound hm (|u| ^ m / (m.factorial : ℝ)) (Eventually.of_forall fun t => by
          rw [norm_div, norm_pow, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
          gcongr
          exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one t))
    · refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _) (fun m => ?_)
        (by simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp |u|).summable)
      calc ∫ t, ‖(u * Real.cos t) ^ m / (m.factorial : ℝ)‖ ∂μ1
          ≤ ∫ _t, |u| ^ m / (m.factorial : ℝ) ∂μ1 := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun t => ?_)
            dsimp only
            rw [norm_div, norm_pow, Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
            gcongr
            exact mul_le_of_le_one_right (abs_nonneg u) (Real.abs_cos_le_one t)
        _ = |u| ^ m / (m.factorial : ℝ) := by simp
  rw [hint_tsum]
  have hterm : ∀ m : ℕ, ∫ t, (u * Real.cos t) ^ m / (m.factorial : ℝ) ∂μ1 =
      if Even m then (u ^ 2 / 4) ^ (m / 2) / ((m / 2).factorial : ℝ) ^ 2 else 0 := by
    intro m
    simp_rw [mul_pow, mul_div_assoc]
    rw [integral_const_mul, integral_div]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have h2r : m = 2 * r := by omega
      rw [if_pos ⟨r, hr⟩, h2r, integral_cos_pow_even r]
      have hdiv2 : 2 * r / 2 = r := by omega
      rw [hdiv2]
      have hfac0 : ((2 * r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hrf0 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_pow, pow_mul]
      field_simp [hfac0, hrf0]
    · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨r, hr⟩), hr, integral_μ1_eq, integral_cos_pow_odd r]
      simp
  simp_rw [hterm]
  have hexp_sum := NormedSpace.expSeries_div_hasSum_exp (u ^ 2 / 4)
  rw [← Real.exp_eq_exp_ℝ] at hexp_sum
  have hsumm_g : Summable (fun r : ℕ => (u ^ 2 / 4) ^ r / (r.factorial : ℝ) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun r => by positivity) (fun r => ?_) hexp_sum.summable
    have hpos : (0 : ℝ) ≤ (u ^ 2 / 4) ^ r := by positivity
    have hfac : (r.factorial : ℝ) ≤ (r.factorial : ℝ) ^ 2 := by
      have h1 : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
      nlinarith
    exact div_le_div_of_nonneg_left hpos (by exact_mod_cast Nat.factorial_pos r) hfac
  have hsum_even : (∑' m : ℕ, if Even m then (u ^ 2 / 4) ^ (m / 2) / ((m / 2).factorial : ℝ) ^ 2 else 0) =
      ∑' r : ℕ, (u ^ 2 / 4) ^ r / (r.factorial : ℝ) ^ 2 := by
    let F : ℕ → ℝ := fun m => if Even m then (u ^ 2 / 4) ^ (m / 2) / ((m / 2).factorial : ℝ) ^ 2 else 0
    have hFeven : (fun r : ℕ => F (2 * r)) = fun r => (u ^ 2 / 4) ^ r / (r.factorial : ℝ) ^ 2 := by
      ext r; dsimp [F]; simp
    have hFodd : (fun r : ℕ => F (2 * r + 1)) = fun _ => 0 := by
      ext r; dsimp [F]; rw [if_neg (Nat.not_even_iff_odd.mpr (odd_two_mul_add_one r))]
    have hsplit := tsum_even_add_odd (f := F) (by rw [hFeven]; exact hsumm_g)
      (by rw [hFodd]; exact summable_zero)
    rw [← hsplit, hFeven, hFodd, tsum_zero, add_zero]
  rw [hsum_even, ← hexp_sum.tsum_eq]
  refine Summable.tsum_le_tsum (fun r => ?_) hsumm_g hexp_sum.summable
  have hpos : (0 : ℝ) ≤ (u ^ 2 / 4) ^ r := by positivity
  have hfac : (r.factorial : ℝ) ≤ (r.factorial : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ r.factorial := by exact_mod_cast Nat.factorial_pos r
    nlinarith
  exact div_le_div_of_nonneg_left hpos (by exact_mod_cast Nat.factorial_pos r) hfac

lemma I0_mono {u₁ u₂ : ℝ} (h0 : 0 ≤ u₁) (h : u₁ ≤ u₂) : I0 u₁ ≤ I0 u₂ := by
  -- Use `I0 u = ∫ cosh (u * cos t) ∂μ1` (via `t ↦ -t` or `t ↦ t + π` on `[-π, π]`)
  have hcosh : ∀ u : ℝ, I0 u = ∫ t, Real.cosh (u * Real.cos t) ∂μ1 := by
    intro u
    have hneg : I0 (-u) = I0 u := by
      unfold I0
      rw [integral_μ1_eq, integral_μ1_eq]
      congr 1
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (f := fun t => Real.exp (-u * Real.cos t)) (μ := volume) (a := -Real.pi) (b := 0) (c := Real.pi)
        ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)
        ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (f := fun t => Real.exp (u * Real.cos t)) (μ := volume) (a := -Real.pi) (b := 0) (c := Real.pi)
        ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)
        ((Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _)
      rw [← h1, ← h2]
      have hL : ∫ t in (-Real.pi)..0, Real.exp (-u * Real.cos t) =
          ∫ t in (0 : ℝ)..Real.pi, Real.exp (u * Real.cos t) := by
        have := intervalIntegral.integral_comp_sub_right
          (f := fun x => Real.exp (-u * Real.cos x)) Real.pi (a := 0) (b := Real.pi)
        simpa [Real.cos_sub_pi] using this.symm
      have hR : ∫ t in (0 : ℝ)..Real.pi, Real.exp (-u * Real.cos t) =
          ∫ t in (-Real.pi)..0, Real.exp (u * Real.cos t) := by
        have := intervalIntegral.integral_comp_add_right
          (f := fun x => Real.exp (-u * Real.cos x)) Real.pi (a := -Real.pi) (b := 0)
        simpa [Real.cos_add_pi] using this.symm
      rw [hL, hR, add_comm]
    have hadd : I0 u + I0 (-u) = ∫ t, (Real.exp (u * Real.cos t) + Real.exp (-(u * Real.cos t))) ∂μ1 := by
      unfold I0
      rw [← integral_add (integrable_exp_cos u) (integrable_exp_cos (-u))]
      congr 1; ext t; ring_nf
    have h2 : 2 * I0 u = ∫ t, 2 * Real.cosh (u * Real.cos t) ∂μ1 := by
      rw [show 2 * I0 u = I0 u + I0 (-u) by linarith, hadd]
      congr 1; ext t; rw [Real.cosh_eq]; ring
    rw [integral_const_mul] at h2
    linarith
  rw [hcosh u₁, hcosh u₂]
  refine integral_mono ?_ ?_ fun t => ?_
  · exact (Real.continuous_cosh.comp (continuous_const.mul Real.continuous_cos)).aestronglyMeasurable |>
      fun hm => Integrable.of_bound hm (Real.cosh |u₁|) (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_le_cosh, abs_mul, abs_abs]
        exact mul_le_of_le_one_right (abs_nonneg u₁) (Real.abs_cos_le_one t))
  · exact (Real.continuous_cosh.comp (continuous_const.mul Real.continuous_cos)).aestronglyMeasurable |>
      fun hm => Integrable.of_bound hm (Real.cosh |u₂|) (Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (Real.cosh_pos _).le, Real.cosh_le_cosh, abs_mul, abs_abs]
        exact mul_le_of_le_one_right (abs_nonneg u₂) (Real.abs_cos_le_one t))
  · rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg (h0.trans h)]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

lemma exp_neg_mul_I0_anti {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) :
    Real.exp (-u₂) * I0 u₂ ≤ Real.exp (-u₁) * I0 u₁ := by
  unfold I0
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((integrable_exp_cos u₂).const_mul _) ((integrable_exp_cos u₁).const_mul _) fun t => ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hc : Real.cos t ≤ 1 := Real.cos_le_one t
  nlinarith

lemma exp_neg_mul_I0_le_inv_sqrt {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) * I0 u ≤ 1 / Real.sqrt u := by
  unfold I0
  rw [integral_μ1_eq, ← mul_assoc, mul_comm (Real.exp (-u)), mul_assoc, ← integral_const_mul]
  have hbound : ∀ t ∈ Set.Icc (-Real.pi) Real.pi,
      Real.exp (-u) * Real.exp (u * Real.cos t) ≤ Real.exp (-(2 * u / Real.pi ^ 2) * t ^ 2) := by
    intro t ht
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hcos : 1 - Real.cos t = 2 * Real.sin (t / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h1
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    have hsin : |t| / Real.pi ≤ |Real.sin (t / 2)| := by
      have hhalf : |t| / 2 ≤ Real.pi / 2 := by
        have h1 : |t| ≤ Real.pi := abs_le.mpr ht
        linarith
      have h2 := Real.mul_le_sin (abs_nonneg (t / 2)) (by simpa [abs_div] using hhalf)
      have habs : |Real.sin (t / 2)| = Real.sin |t / 2| := by
        rcases le_total 0 (t / 2) with hp | hn
        · rw [abs_of_nonneg hp, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp (by linarith [ht.2]))]
        · rw [abs_of_nonpos hn, show |Real.sin (t / 2)| = |Real.sin (-(t / 2))| by rw [Real.sin_neg, abs_neg],
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hn) (by linarith [ht.1]))]
      rw [habs]
      have hdiv : 2 / Real.pi * |t / 2| = |t| / Real.pi := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      linarith
    have hsq : t ^ 2 / Real.pi ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
      have h1 : (|t| / Real.pi) ^ 2 ≤ |Real.sin (t / 2)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin 2
      simpa [div_pow, sq_abs] using h1
    have h2 : 2 * t ^ 2 / Real.pi ^ 2 ≤ 1 - Real.cos t := by
      rw [hcos, mul_div_assoc]; linarith
    have h3 : u * (2 * t ^ 2 / Real.pi ^ 2) ≤ u * (1 - Real.cos t) :=
      mul_le_mul_of_nonneg_left h2 hu.le
    linarith [show u * (2 * t ^ 2 / Real.pi ^ 2) = (2 * u / Real.pi ^ 2) * t ^ 2 by ring]
  have hle1 : ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (-u) * Real.exp (u * Real.cos t) ≤
      ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (-(2 * u / Real.pi ^ 2) * t ^ 2) :=
    setIntegral_mono_on
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))).integrableOn_Icc)
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).integrableOn_Icc)
      measurableSet_Icc hbound
  have hle2 : ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (-(2 * u / Real.pi ^ 2) * t ^ 2) ≤
      ∫ t : ℝ, Real.exp (-(2 * u / Real.pi ^ 2) * t ^ 2) :=
    setIntegral_le_integral (integrable_exp_neg_mul_sq (by positivity))
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have hgauss : ∫ t : ℝ, Real.exp (-(2 * u / Real.pi ^ 2) * t ^ 2) =
      Real.sqrt (Real.pi / (2 * u / Real.pi ^ 2)) :=
    integral_gaussian (2 * u / Real.pi ^ 2)
  have hpi : 0 < Real.pi := Real.pi_pos
  calc (1 / (2 * Real.pi)) * ∫ t in Set.Icc (-Real.pi) Real.pi, Real.exp (-u) * Real.exp (u * Real.cos t)
      ≤ (1 / (2 * Real.pi)) * Real.sqrt (Real.pi / (2 * u / Real.pi ^ 2)) := by
        rw [← hgauss]
        exact mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)
    _ ≤ 1 / Real.sqrt u := by
        have hsq : Real.pi / (2 * u / Real.pi ^ 2) = Real.pi ^ 3 / (2 * u) := by
          field_simp [hpi.ne', hu.ne']
        rw [hsq]
        have hpi8 : Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
        rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hu)]
        rw [one_mul]
        have hLHS_nn : 0 ≤ Real.sqrt (Real.pi ^ 3 / (2 * u)) * Real.sqrt u := by positivity
        have hRHS_nn : 0 ≤ 2 * Real.pi := by positivity
        nlinarith [Real.sq_sqrt (show 0 ≤ Real.pi ^ 3 / (2 * u) by positivity),
          Real.sq_sqrt hu.le,
          show (Real.sqrt (Real.pi ^ 3 / (2 * u)) * Real.sqrt u) ^ 2 = Real.pi ^ 3 / 2 by
            rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hu.le]
            field_simp [hu.ne'],
          show Real.pi ^ 3 / 2 ≤ (2 * Real.pi) ^ 2 by nlinarith [sq_nonneg Real.pi]]

/-! ### Section 7: Watson's integral bound `watson_le` and closed NB bound `closedNB_sum_le` -/

lemma exp_neg_mul_I0_measurable : Measurable (fun u : ℝ => Real.exp (-u) * I0 u) :=
  Antitone.measurable (fun _ _ h => exp_neg_mul_I0_anti h)

lemma integrableOn_Ioi_exp_neg_I0_pow {k : ℕ} (hk : 4 ≤ k) :
    IntegrableOn (fun u : ℝ => (Real.exp (-u) * I0 u) ^ k) (Set.Ioi 0) := by
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 2 ∪ Set.Ioi 2 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)).symm
  rw [hsplit]
  refine IntegrableOn.union ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun u : ℝ => (Real.exp (-u) * I0 u) ^ k)
        (volume.restrict (Set.Ioc 0 2)) :=
      (exp_neg_mul_I0_measurable.pow_const k).aestronglyMeasurable
    have hbdd : ∀ᵐ u ∂(volume.restrict (Set.Ioc 0 2)), ‖(Real.exp (-u) * I0 u) ^ k‖ ≤ 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hnn : 0 ≤ Real.exp (-u) * I0 u := mul_nonneg (Real.exp_pos _).le (I0_nonneg u)
      have hle1 : Real.exp (-u) * I0 u ≤ 1 := by
        calc Real.exp (-u) * I0 u ≤ Real.exp (-0) * I0 0 := exp_neg_mul_I0_anti hu.1.le
          _ = 1 := by simp [I0]
      rw [Real.norm_of_nonneg (pow_nonneg hnn k)]
      exact pow_le_one₀ hnn hle1
    have hfin : volume (Set.Ioc (0 : ℝ) 2) < ⊤ := by simp [Real.volume_Ioc]
    exact IntegrableOn.of_bound hfin hmeas 1 hbdd
  · have hdom : IntegrableOn (fun u : ℝ => u ^ (-((k : ℝ) / 2))) (Set.Ioi 2) := by
      refine integrableOn_Ioi_rpow_of_lt ?_ (by norm_num : (0 : ℝ) < 2)
      have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    refine hdom.mono' (exp_neg_mul_I0_measurable.pow_const k).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans (by norm_num) hu
    have hnn : 0 ≤ Real.exp (-u) * I0 u := mul_nonneg (Real.exp_pos _).le (I0_nonneg u)
    rw [Real.norm_of_nonneg (pow_nonneg hnn k)]
    calc (Real.exp (-u) * I0 u) ^ k
        ≤ (1 / Real.sqrt u) ^ k := pow_le_pow_left₀ hnn (exp_neg_mul_I0_le_inv_sqrt hu_pos) k
      _ = u ^ (-((k : ℝ) / 2)) := by
          rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) k,
            ← Real.rpow_mul hu_pos.le, ← Real.rpow_neg hu_pos.le]
          congr 1; ring

lemma exp_le_quad_plus_cube_mul_exp {y : ℝ} (hy : 0 ≤ y) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + (y ^ 3 / 6) * Real.exp y := by
  have hsum := NormedSpace.expSeries_div_hasSum_exp y
  rw [← Real.exp_eq_exp_ℝ] at hsum
  have hshift := (hasSum_nat_add_iff' 3).mpr hsum
  have hhead : ∑ i ∈ Finset.range 3, y ^ i / (i.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
    simp [Finset.sum_range_succ]
  rw [hhead] at hshift
  have htail : (∑' m : ℕ, y ^ (m + 3) / ((m + 3).factorial : ℝ)) ≤ (y ^ 3 / 6) * Real.exp y := by
    rw [← hsum.tsum_eq, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun m => ?_) hshift.summable (hsum.summable.mul_left _)
    rw [pow_add]
    have hfac : (6 : ℝ) * (m.factorial : ℝ) ≤ ((m + 3).factorial : ℝ) := by
      have : 6 * m.factorial ≤ (m + 3).factorial := by
        have h6a : 6 ≤ (m + 3) * (m + 2) := by nlinarith
        have h6 : 6 ≤ (m + 3) * (m + 2) * (m + 1) := by nlinarith
        calc 6 * m.factorial ≤ (m + 3) * (m + 2) * (m + 1) * m.factorial := Nat.mul_le_mul_right _ h6
          _ = (m + 3).factorial := by
              rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]; ring
      exact_mod_cast this
    have hpos : (0 : ℝ) < 6 * (m.factorial : ℝ) := by positivity
    calc y ^ m * y ^ 3 / ((m + 3).factorial : ℝ)
        ≤ y ^ m * y ^ 3 / (6 * (m.factorial : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) hpos hfac
      _ = y ^ 3 / 6 * (y ^ m / (m.factorial : ℝ)) := by ring
  linarith [hshift.tsum_eq]

lemma integrableOn_Ioi_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(a * t))) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ => ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp (-(a / 2) * t))
      (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 0).const_mul _
  refine hdom.mono' ((continuous_pow n).mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id).neg)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg ht0.le n) (Real.exp_pos _).le)]
  have hexp_ge : ((a / 2) * t) ^ n / (n.factorial : ℝ) ≤ Real.exp ((a / 2) * t) := by
    have hsum := NormedSpace.expSeries_div_hasSum_exp ((a / 2) * t)
    rw [← Real.exp_eq_exp_ℝ] at hsum
    exact le_hasSum hsum n (fun j _ => by positivity)
  have htn : t ^ n ≤ ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp ((a / 2) * t) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at hexp_ge
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  calc t ^ n * Real.exp (-(a * t))
      ≤ ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp ((a / 2) * t) * Real.exp (-(a * t)) :=
        mul_le_mul_of_nonneg_right htn (Real.exp_pos _).le
    _ = ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp (-(a / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma tendsto_pow_mul_exp_neg_mul {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun t : ℝ => t ^ n * Real.exp (-(a * t))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t : ℝ => ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp (-(a / 2) * t))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -(a / 2) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul ((n.factorial : ℝ) / (a / 2) ^ n)
  refine squeeze_zero' (eventually_atTop.mpr ⟨0, fun t ht => by positivity⟩)
    (eventually_atTop.mpr ⟨0, fun t ht => ?_⟩) h0
  have hexp_ge : ((a / 2) * t) ^ n / (n.factorial : ℝ) ≤ Real.exp ((a / 2) * t) := by
    have hsum := NormedSpace.expSeries_div_hasSum_exp ((a / 2) * t)
    rw [← Real.exp_eq_exp_ℝ] at hsum
    exact le_hasSum hsum n (fun j _ => by positivity)
  have htn : t ^ n ≤ ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp ((a / 2) * t) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at hexp_ge
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  calc t ^ n * Real.exp (-(a * t))
      ≤ ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp ((a / 2) * t) * Real.exp (-(a * t)) :=
        mul_le_mul_of_nonneg_right htn (Real.exp_pos _).le
    _ = ((n.factorial : ℝ) / (a / 2) ^ n) * Real.exp (-(a / 2) * t) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

lemma integral_Ioi_pow_mul_exp_neg {a : ℝ} (ha : 0 < a) :
    ∀ n : ℕ, ∫ t in Set.Ioi (0 : ℝ), t ^ n * Real.exp (-(a * t)) =
      (n.factorial : ℝ) / a ^ (n + 1) := by
  intro n
  induction n with
  | zero =>
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -Real.exp (-(a * t)) / a) (x ^ 0 * Real.exp (-(a * x))) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => -(a * t)) (-a) x := by
        have h := (hasDerivAt_id x).const_mul (-a)
        simpa [neg_mul] using h
      have h2 := (Real.hasDerivAt_exp _).comp x h1
      have h3 := (h2.neg).div_const a
      exact h3.congr_deriv (by
        simp only [pow_zero, one_mul, mul_neg, neg_neg, mul_div_cancel_right₀ _ ha.ne'])
    have htend : Tendsto (fun t : ℝ => -Real.exp (-(a * t)) / a) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_mul_exp_neg_mul ha 0).neg).div_const a
    have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_Ioi_pow_mul_exp_neg ha 0) htend
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, zero_sub, mul_zero, neg_zero,
      Real.exp_zero, neg_div, neg_neg] at h ⊢
    exact h
  | succ m ih =>
    let F : ℝ → ℝ := fun t => -(t ^ (m + 1) * Real.exp (-(a * t))) / a
    let F' : ℝ → ℝ := fun t => t ^ (m + 1) * Real.exp (-(a * t)) -
      (((m + 1 : ℕ) : ℝ) / a) * (t ^ m * Real.exp (-(a * t)))
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' x) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => t ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * x ^ m) x := by
        simpa using hasDerivAt_pow (m + 1) x
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(a * t))) (Real.exp (-(a * x)) * (-a)) x := by
        have hlin : HasDerivAt (fun t : ℝ => -(a * t)) (-a) x := by
          simpa [neg_mul] using (hasDerivAt_id x).const_mul (-a)
        exact (Real.hasDerivAt_exp _).comp x hlin
      have h3 := (HasDerivAt.neg (h1.mul h2)).div_const a
      exact h3.congr_deriv (by
        dsimp [F']
        field_simp [ha.ne']
        ring)
    have hF'_int : IntegrableOn F' (Set.Ioi 0) :=
      (integrableOn_Ioi_pow_mul_exp_neg ha (m + 1)).sub
        ((integrableOn_Ioi_pow_mul_exp_neg ha m).const_mul _)
    have htend : Tendsto F atTop (𝓝 0) := by
      simpa [F] using ((tendsto_pow_mul_exp_neg_mul ha (m + 1)).neg).div_const a
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hftc
    have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
        (∫ t in Set.Ioi (0 : ℝ), t ^ (m + 1) * Real.exp (-(a * t))) -
        (((m + 1 : ℕ) : ℝ) / a) * ∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(a * t)) := by
      dsimp only [F']
      rw [integral_sub (integrableOn_Ioi_pow_mul_exp_neg ha (m + 1))
        ((integrableOn_Ioi_pow_mul_exp_neg ha m).const_mul _), integral_const_mul]
    rw [hsplit, ih] at hftc
    have hgoal : ∫ t in Set.Ioi (0 : ℝ), t ^ (m + 1) * Real.exp (-(a * t)) =
        (((m + 1 : ℕ) : ℝ) / a) * ((m.factorial : ℝ) / a ^ (m + 1)) := by linarith
    rw [hgoal, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    field_simp [ha.ne']
    ring

/-- Explicit Watson integral bound for `k ≥ 50`. -/
lemma watson_le {k : ℕ} (hk : 50 ≤ k) :
    (k : ℝ) * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * I0 u) ^ k ≤
      1 + 1 / (2 * (k : ℝ)) + 3 / (4 * (k : ℝ) ^ 2) + 8 / (k : ℝ) ^ 3 := by
  set K : ℝ := (k : ℝ)
  have hK50 : (50 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
  have hKpos : 0 < K := by linarith
  have hint_all : IntegrableOn (fun u : ℝ => (Real.exp (-u) * I0 u) ^ k) (Set.Ioi 0) :=
    integrableOn_Ioi_exp_neg_I0_pow (by omega)
  have hint1 : IntegrableOn (fun u : ℝ => (Real.exp (-u) * I0 u) ^ k) (Set.Ioc 0 (1 / 2)) :=
    hint_all.mono_set (fun u hu => hu.1)
  have hint2 : IntegrableOn (fun u : ℝ => (Real.exp (-u) * I0 u) ^ k) (Set.Ioc (1 / 2) 2) :=
    hint_all.mono_set (fun u hu => lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hu.1)
  have hint3 : IntegrableOn (fun u : ℝ => (Real.exp (-u) * I0 u) ^ k) (Set.Ioi 2) :=
    hint_all.mono_set (fun u hu => lt_trans (by norm_num : (0 : ℝ) < 2) hu)
  have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 (1 / 2) ∪ Set.Ioi (1 / 2) :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm
  have hsplit2 : Set.Ioi (1 / 2 : ℝ) = Set.Ioc (1 / 2) 2 ∪ Set.Ioi 2 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1 / 2 : ℝ) ≤ 2)).symm
  have hdisj1 : Disjoint (Set.Ioc (0 : ℝ) (1 / 2)) (Set.Ioi (1 / 2)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
  have hdisj2 : Disjoint (Set.Ioc (1 / 2 : ℝ) 2) (Set.Ioi 2) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
  have hint23 : IntegrableOn (fun u : ℝ => (Real.exp (-u) * I0 u) ^ k) (Set.Ioi (1 / 2)) :=
    hint_all.mono_set (fun u hu => lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hu)
  have htot : ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * I0 u) ^ k =
      (∫ u in Set.Ioc (0 : ℝ) (1 / 2), (Real.exp (-u) * I0 u) ^ k) +
      (∫ u in Set.Ioc (1 / 2 : ℝ) 2, (Real.exp (-u) * I0 u) ^ k) +
      (∫ u in Set.Ioi (2 : ℝ), (Real.exp (-u) * I0 u) ^ k) := by
    rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ioi hint1 hint23,
      hsplit2, setIntegral_union hdisj2 measurableSet_Ioi hint2 hint3, add_assoc]
  rw [htot, mul_add, mul_add]
  -- Piece 1: `(0, 1/2]`
  have hP1 : K * ∫ u in Set.Ioc (0 : ℝ) (1 / 2), (Real.exp (-u) * I0 u) ^ k ≤
      1 + 1 / (2 * K) + 3 / (4 * K ^ 2) + 5 / K ^ 3 := by
    have hpt1 : ∀ u ∈ Set.Ioc (0 : ℝ) (1 / 2),
        (Real.exp (-u) * I0 u) ^ k ≤ Real.exp (-(K * u) + K * u ^ 2 / 4) := by
      intro u _
      have h1 : Real.exp (-u) * I0 u ≤ Real.exp (-u + u ^ 2 / 4) := by
        calc Real.exp (-u) * I0 u ≤ Real.exp (-u) * Real.exp (u ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left (I0_le_exp_sq_div_four u) (Real.exp_pos _).le
          _ = Real.exp (-u + u ^ 2 / 4) := (Real.exp_add _ _).symm
      calc (Real.exp (-u) * I0 u) ^ k
          ≤ (Real.exp (-u + u ^ 2 / 4)) ^ k :=
            pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (I0_nonneg u)) h1 k
        _ = Real.exp (K * (-u + u ^ 2 / 4)) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp (-(K * u) + K * u ^ 2 / 4) := by congr 1; ring
    have hcont_exp : Continuous (fun u : ℝ => Real.exp (-(K * u) + K * u ^ 2 / 4)) :=
      Real.continuous_exp.comp ((continuous_const.mul continuous_id).neg.add
        ((continuous_const.mul (continuous_pow 2)).div_const 4))
    have hle1 : ∫ u in Set.Ioc (0 : ℝ) (1 / 2), (Real.exp (-u) * I0 u) ^ k ≤
        ∫ u in Set.Ioc (0 : ℝ) (1 / 2), Real.exp (-(K * u) + K * u ^ 2 / 4) :=
      setIntegral_mono_on hint1 hcont_exp.integrableOn_Ioc measurableSet_Ioc hpt1
    -- Substitute `t = K * u`: `K * ∫_{0}^{1/2} f(K*u) du = ∫_{0}^{K/2} f(t) dt`
    have hsub : K * ∫ u in Set.Ioc (0 : ℝ) (1 / 2), Real.exp (-(K * u) + K * u ^ 2 / 4) =
        ∫ t in Set.Ioc (0 : ℝ) (K / 2), Real.exp (-t + t ^ 2 / (4 * K)) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ K / 2)]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun t : ℝ => Real.exp (-t + t ^ 2 / (4 * K))) (a := 0) (b := 1 / 2) hKpos.ne'
      simp only [mul_zero, mul_one_div, smul_eq_mul] at hcomp
      have heq_fn : (fun u : ℝ => Real.exp (-(K * u) + K * u ^ 2 / 4)) =
          (fun u : ℝ => Real.exp (-(K * u) + (K * u) ^ 2 / (4 * K))) := by
        ext u; congr 1; field_simp [hKpos.ne']
      rw [heq_fn, hcomp, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
    -- Bound integrand on `(0, K/2]` by a sum of `t^n * exp(-a*t)` terms!
    let g : ℝ → ℝ := fun t =>
      Real.exp (-t) + (1 / (4 * K)) * (t ^ 2 * Real.exp (-t)) +
      (1 / (32 * K ^ 2)) * (t ^ 4 * Real.exp (-t)) +
      (1 / (384 * K ^ 3)) * (t ^ 6 * Real.exp (-((7 / 8 : ℝ) * t)))
    have hpt2 : ∀ t ∈ Set.Ioc (0 : ℝ) (K / 2),
        Real.exp (-t + t ^ 2 / (4 * K)) ≤ g t := by
      intro t ht
      let y := t ^ 2 / (4 * K)
      have hy0 : 0 ≤ y := by dsimp [y]; positivity
      have hy_le : y ≤ t / 8 := by
        dsimp [y]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [ht.1, ht.2]
      have hexp_y := exp_le_quad_plus_cube_mul_exp hy0
      have hexp_y_le : Real.exp y ≤ Real.exp (t / 8) := Real.exp_le_exp.mpr hy_le
      have h3 : Real.exp (-t + y) = Real.exp (-t) * Real.exp y := Real.exp_add _ _
      rw [show -t + t ^ 2 / (4 * K) = -t + y from rfl, h3]
      calc Real.exp (-t) * Real.exp y
          ≤ Real.exp (-t) * (1 + y + y ^ 2 / 2 + (y ^ 3 / 6) * Real.exp (t / 8)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have : (y ^ 3 / 6) * Real.exp y ≤ (y ^ 3 / 6) * Real.exp (t / 8) :=
              mul_le_mul_of_nonneg_left hexp_y_le (by positivity)
            linarith
        _ = g t := by
            dsimp [g, y]
            have hexp78 : Real.exp (-t) * Real.exp (t / 8) = Real.exp (-((7 / 8 : ℝ) * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (-t) * (1 + t ^ 2 / (4 * K) + (t ^ 2 / (4 * K)) ^ 2 / 2 +
                    (t ^ 2 / (4 * K)) ^ 3 / 6 * Real.exp (t / 8))
                = Real.exp (-t) + (1 / (4 * K)) * (t ^ 2 * Real.exp (-t)) +
                  (1 / (32 * K ^ 2)) * (t ^ 4 * Real.exp (-t)) +
                  (1 / (384 * K ^ 3)) * (t ^ 6 * (Real.exp (-t) * Real.exp (t / 8))) := by
                    field_simp [hKpos.ne']; ring
              _ = g t := by rw [hexp78]
    have hg_int : IntegrableOn g (Set.Ioi 0) := by
      have i0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
        simpa using integrableOn_Ioi_pow_mul_exp_neg (a := 1) one_pos 0
      have i2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Ioi 0) := by
        simpa using integrableOn_Ioi_pow_mul_exp_neg (a := 1) one_pos 2
      have i4 : IntegrableOn (fun t : ℝ => t ^ 4 * Real.exp (-t)) (Set.Ioi 0) := by
        simpa using integrableOn_Ioi_pow_mul_exp_neg (a := 1) one_pos 4
      have i6 : IntegrableOn (fun t : ℝ => t ^ 6 * Real.exp (-((7 / 8 : ℝ) * t))) (Set.Ioi 0) :=
        integrableOn_Ioi_pow_mul_exp_neg (a := 7 / 8) (by norm_num) 6
      exact ((i0.add (i2.const_mul _)).add (i4.const_mul _)).add (i6.const_mul _)
    have hcont_t : Continuous (fun t : ℝ => Real.exp (-t + t ^ 2 / (4 * K))) :=
      Real.continuous_exp.comp (continuous_id.neg.add ((continuous_pow 2).div_const _))
    have hle2 : ∫ t in Set.Ioc (0 : ℝ) (K / 2), Real.exp (-t + t ^ 2 / (4 * K)) ≤
        ∫ t in Set.Ioi (0 : ℝ), g t := by
      calc ∫ t in Set.Ioc (0 : ℝ) (K / 2), Real.exp (-t + t ^ 2 / (4 * K))
          ≤ ∫ t in Set.Ioc (0 : ℝ) (K / 2), g t :=
            setIntegral_mono_on hcont_t.integrableOn_Ioc
              (hg_int.mono_set (fun t ht => ht.1)) measurableSet_Ioc hpt2
        _ ≤ ∫ t in Set.Ioi (0 : ℝ), g t :=
            setIntegral_mono_set hg_int
              (Eventually.of_forall fun t => by
                dsimp [g]
                by_cases ht : 0 ≤ t
                · positivity
                · -- wait, `g t ≥ 0` everywhere since `t^2, t^4, t^6 ≥ 0`!
                  have : 0 ≤ t ^ 2 := sq_nonneg t
                  have : 0 ≤ t ^ 4 := by positivity
                  have : 0 ≤ t ^ 6 := by positivity
                  positivity)
              (Eventually.of_forall fun t ht => ht.1)
    have hg_val : ∫ t in Set.Ioi (0 : ℝ), g t =
        1 + 1 / (2 * K) + 3 / (4 * K ^ 2) +
        (1 / (384 * K ^ 3)) * ((Nat.factorial 6 : ℝ) / (7 / 8 : ℝ) ^ 7) := by
      have i0 : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) := by
        simpa using integrableOn_Ioi_pow_mul_exp_neg (a := 1) one_pos 0
      have i2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-t)) (Set.Ioi 0) := by
        simpa using integrableOn_Ioi_pow_mul_exp_neg (a := 1) one_pos 2
      have i4 : IntegrableOn (fun t : ℝ => t ^ 4 * Real.exp (-t)) (Set.Ioi 0) := by
        simpa using integrableOn_Ioi_pow_mul_exp_neg (a := 1) one_pos 4
      have i6 : IntegrableOn (fun t : ℝ => t ^ 6 * Real.exp (-((7 / 8 : ℝ) * t))) (Set.Ioi 0) :=
        integrableOn_Ioi_pow_mul_exp_neg (a := 7 / 8) (by norm_num) 6
      have i02 : IntegrableOn (fun t : ℝ =>
          Real.exp (-t) + (1 / (4 * K)) * (t ^ 2 * Real.exp (-t))) (Set.Ioi 0) :=
        i0.add (i2.const_mul _)
      have i024 : IntegrableOn (fun t : ℝ =>
          Real.exp (-t) + (1 / (4 * K)) * (t ^ 2 * Real.exp (-t)) +
          (1 / (32 * K ^ 2)) * (t ^ 4 * Real.exp (-t))) (Set.Ioi 0) :=
        i02.add (i4.const_mul _)
      dsimp only [g]
      rw [integral_add i024 (i6.const_mul _),
        integral_add i02 (i4.const_mul _),
        integral_add i0 (i2.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      have v0 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) = 1 := by
        simpa using integral_Ioi_pow_mul_exp_neg (a := 1) one_pos 0
      have v2 : ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-t) = 2 := by
        simpa [Nat.factorial] using integral_Ioi_pow_mul_exp_neg (a := 1) one_pos 2
      have v4 : ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-t) = 24 := by
        simpa [Nat.factorial] using integral_Ioi_pow_mul_exp_neg (a := 1) one_pos 4
      have v6 : ∫ t in Set.Ioi (0 : ℝ), t ^ 6 * Real.exp (-((7 / 8 : ℝ) * t)) =
          (Nat.factorial 6 : ℝ) / (7 / 8 : ℝ) ^ 7 :=
        integral_Ioi_pow_mul_exp_neg (a := 7 / 8) (by norm_num) 6
      rw [v0, v2, v4, v6]
      field_simp [hKpos.ne']
      ring
    have hcoeff : (1 / (384 * K ^ 3)) * ((Nat.factorial 6 : ℝ) / (7 / 8 : ℝ) ^ 7) ≤ 5 / K ^ 3 := by
      rw [show (1 / (384 * K ^ 3)) * ((Nat.factorial 6 : ℝ) / (7 / 8 : ℝ) ^ 7) =
        ((Nat.factorial 6 : ℝ) / (384 * (7 / 8 : ℝ) ^ 7)) / K ^ 3 by ring]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      norm_num [Nat.factorial]
    calc K * ∫ u in Set.Ioc (0 : ℝ) (1 / 2), (Real.exp (-u) * I0 u) ^ k
        ≤ K * ∫ u in Set.Ioc (0 : ℝ) (1 / 2), Real.exp (-(K * u) + K * u ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hle1 hKpos.le
      _ = ∫ t in Set.Ioc (0 : ℝ) (K / 2), Real.exp (-t + t ^ 2 / (4 * K)) := hsub
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), g t := hle2
      _ ≤ 1 + 1 / (2 * K) + 3 / (4 * K ^ 2) + 5 / K ^ 3 := by rw [hg_val]; linarith
  -- Piece 2: `(1/2, 2]`
  have hP2 : K * ∫ u in Set.Ioc (1 / 2 : ℝ) 2, (Real.exp (-u) * I0 u) ^ k ≤ 1 / K ^ 3 := by
    have hpt : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) 2,
        (Real.exp (-u) * I0 u) ^ k ≤ Real.exp (-((7 / 16 : ℝ) * K)) := by
      intro u hu
      have h1 : Real.exp (-u) * I0 u ≤ Real.exp (-(7 / 16 : ℝ)) := by
        calc Real.exp (-u) * I0 u
            ≤ Real.exp (-(1 / 2 : ℝ)) * I0 (1 / 2) := exp_neg_mul_I0_anti hu.1.le
          _ ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp ((1 / 2 : ℝ) ^ 2 / 4) :=
              mul_le_mul_of_nonneg_left (I0_le_exp_sq_div_four _) (Real.exp_pos _).le
          _ = Real.exp (-(7 / 16 : ℝ)) := by rw [← Real.exp_add]; congr 1; norm_num
      calc (Real.exp (-u) * I0 u) ^ k
          ≤ (Real.exp (-(7 / 16 : ℝ))) ^ k :=
            pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (I0_nonneg u)) h1 k
        _ = Real.exp (-((7 / 16 : ℝ) * K)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hle1 : ∫ u in Set.Ioc (1 / 2 : ℝ) 2, (Real.exp (-u) * I0 u) ^ k ≤
        (3 / 2 : ℝ) * Real.exp (-((7 / 16 : ℝ) * K)) := by
      calc ∫ u in Set.Ioc (1 / 2 : ℝ) 2, (Real.exp (-u) * I0 u) ^ k
          ≤ ∫ _u in Set.Ioc (1 / 2 : ℝ) 2, Real.exp (-((7 / 16 : ℝ) * K)) :=
            setIntegral_mono_on hint2 (integrableOn_const (by simp [Real.volume_Ioc]))
              measurableSet_Ioc hpt
        _ = (3 / 2 : ℝ) * Real.exp (-((7 / 16 : ℝ) * K)) := by
            rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
            norm_num
    -- Use `exp(y) ≥ y^12 / 12!` for `y = (7/16) * K`!
    have hexp12 : ((7 / 16 : ℝ) * K) ^ 12 / (Nat.factorial 12 : ℝ) ≤ Real.exp ((7 / 16 : ℝ) * K) := by
      have hsum := NormedSpace.expSeries_div_hasSum_exp ((7 / 16 : ℝ) * K)
      rw [← Real.exp_eq_exp_ℝ] at hsum
      exact le_hasSum hsum 12 (fun j _ => by positivity)
    have hbound : K * ((3 / 2 : ℝ) * Real.exp (-((7 / 16 : ℝ) * K))) ≤ 1 / K ^ 3 := by
      rw [Real.exp_neg, le_div_iff₀ (by positivity)]
      have hpos_e : 0 < Real.exp ((7 / 16 : ℝ) * K) := Real.exp_pos _
      rw [show K * ((3 / 2 : ℝ) * (Real.exp ((7 / 16 : ℝ) * K))⁻¹) * K ^ 3 =
        (3 / 2 : ℝ) * K ^ 4 / Real.exp ((7 / 16 : ℝ) * K) by ring]
      rw [div_le_one hpos_e]
      refine le_trans ?_ hexp12
      have hK8 : (50 : ℝ) ^ 8 ≤ K ^ 8 := pow_le_pow_left₀ (by norm_num) hK50 8
      have hnum : (3 / 2 : ℝ) * (Nat.factorial 12 : ℝ) ≤ (7 / 16 : ℝ) ^ 12 * (50 : ℝ) ^ 8 := by
        norm_num [Nat.factorial]
      rw [le_div_iff₀ (by positivity), mul_pow]
      nlinarith [pow_pos hKpos 4]
    exact (mul_le_mul_of_nonneg_left hle1 hKpos.le).trans hbound
  -- Piece 3: `(2, ∞)`
  have hP3 : K * ∫ u in Set.Ioi (2 : ℝ), (Real.exp (-u) * I0 u) ^ k ≤ 1 / K ^ 3 := by
    have hdom : IntegrableOn (fun u : ℝ => u ^ (-((K : ℝ) / 2))) (Set.Ioi 2) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by norm_num)
    have hpt : ∀ u ∈ Set.Ioi (2 : ℝ), (Real.exp (-u) * I0 u) ^ k ≤ u ^ (-(K / 2)) := by
      intro u hu
      have hu_pos : 0 < u := lt_trans (by norm_num) hu
      have hnn : 0 ≤ Real.exp (-u) * I0 u := mul_nonneg (Real.exp_pos _).le (I0_nonneg u)
      calc (Real.exp (-u) * I0 u) ^ k
          ≤ (1 / Real.sqrt u) ^ k := pow_le_pow_left₀ hnn (exp_neg_mul_I0_le_inv_sqrt hu_pos) k
        _ = u ^ (-(K / 2)) := by
            rw [one_div, inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (u ^ (1 / 2 : ℝ)) k,
              ← Real.rpow_mul hu_pos.le, ← Real.rpow_neg hu_pos.le]
            congr 1; ring
    have hle1 : ∫ u in Set.Ioi (2 : ℝ), (Real.exp (-u) * I0 u) ^ k ≤
        ∫ u in Set.Ioi (2 : ℝ), u ^ (-(K / 2)) :=
      setIntegral_mono_on hint3 hdom measurableSet_Ioi hpt
    have hint_val : ∫ u in Set.Ioi (2 : ℝ), u ^ (-(K / 2)) =
        -(2 : ℝ) ^ (-(K / 2) + 1) / (-(K / 2) + 1) :=
      integral_Ioi_rpow_of_lt (by linarith) (by norm_num)
    have hpow2 : (6 : ℝ) * K ^ 3 ≤ (2 : ℝ) ^ (k / 2) := by
      have hm25 : 25 ≤ k / 2 := by omega
      have hind : ∀ m : ℕ, 25 ≤ m → 6 * (2 * m + 1) ^ 3 ≤ 2 ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hstep : 6 * (2 * (m + 1) + 1) ^ 3 ≤ 2 * (6 * (2 * m + 1) ^ 3) := by
            nlinarith [sq_nonneg m]
          calc 6 * (2 * (m + 1) + 1) ^ 3
              ≤ 2 * (6 * (2 * m + 1) ^ 3) := hstep
            _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (m + 1) := by rw [pow_succ, mul_comm]
      have h1 : 6 * k ^ 3 ≤ 6 * (2 * (k / 2) + 1) ^ 3 := by
        have hk_le : k ≤ 2 * (k / 2) + 1 := by omega
        gcongr
      have h2 : 6 * k ^ 3 ≤ 2 ^ (k / 2) := h1.trans (hind (k / 2) hm25)
      dsimp [K]; exact_mod_cast h2
    have h2rpow : ((2 : ℝ) ^ (k / 2)) ≤ (2 : ℝ) ^ (K / 2) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hnat : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      have hreal : (2 : ℝ) * ((k / 2 : ℕ) : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hnat
      linarith
    have hbound : K * (-(2 : ℝ) ^ (-(K / 2) + 1) / (-(K / 2) + 1)) ≤ 1 / K ^ 3 := by
      have heq : -(2 : ℝ) ^ (-(K / 2) + 1) / (-(K / 2) + 1) =
          2 / ((K / 2 - 1) * (2 : ℝ) ^ (K / 2)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
        have hpos1 : 0 < K / 2 - 1 := by linarith
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (K / 2) := by positivity
        have hneg : -(K / 2) + 1 = -(K / 2 - 1) := by ring
        rw [hneg, div_neg, neg_div, neg_neg]
        field_simp [hpos1.ne', hpos2.ne']
      rw [heq]
      have hpos1 : 0 < K / 2 - 1 := by linarith
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (K / 2) := by positivity
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : K * 2 * K ^ 3 ≤ (K / 2 - 1) * (6 * K ^ 3) := by nlinarith [pow_pos hKpos 3]
      nlinarith [hpow2.trans h2rpow]
    exact (mul_le_mul_of_nonneg_left (hle1.trans_eq hint_val) hKpos.le).trans hbound
  have h511 : 5 / K ^ 3 + 1 / K ^ 3 + 1 / K ^ 3 ≤ 8 / K ^ 3 := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith [hP1, hP2, hP3, h511]

lemma integral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) = 1 / c := by
  simpa using integral_Ioi_pow_mul_exp_neg hc 0

/-- Exact Fourier upper bound on the finite partial sum of closed non-backtracking walks. -/
lemma closedNB_sum_le {k : ℕ} (hk : 50 ≤ k) (N : ℕ) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1 / (2 * (k : ℝ) - 1)) :
    ∑ l ∈ Finset.range (N + 1), (closedNBCount l k : ℝ) * x ^ l ≤
      ((1 - x ^ 2) / (1 + (2 * (k : ℝ) - 1) * x ^ 2)) *
        ((k : ℝ) * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * I0 u) ^ k) := by
  set K : ℝ := (k : ℝ)
  set q : ℝ := 2 * K - 1
  have hK50 : (50 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
  have hKpos : 0 < K := by linarith
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hqx_lt1 : q * x < 1 := by
    rwa [mul_comm, ← lt_div_iff₀ hq_pos]
  have hx_lt1 : x < 1 := by nlinarith
  let D : (Fin k → ℝ) → ℝ := fun θ => 1 - gCos k θ * x + q * x ^ 2
  have hc_pos : 0 < (1 - x) * (1 - q * x) := mul_pos (by linarith) (by linarith)
  have hD_lb : ∀ θ : Fin k → ℝ, (1 - x) * (1 - q * x) ≤ D θ := by
    intro θ
    have hg : gCos k θ ≤ 2 * K := by
      unfold gCos
      calc ∑ j : Fin k, 2 * Real.cos (θ j)
          ≤ ∑ _j : Fin k, (2 : ℝ) := Finset.sum_le_sum fun j _ => by linarith [Real.cos_le_one (θ j)]
        _ = 2 * K := by simp [K]; ring
    dsimp [D, q] at *
    nlinarith
  have hD_pos : ∀ θ, 0 < D θ := fun θ => lt_of_lt_of_le hc_pos (hD_lb θ)
  have hD_cont : Continuous D :=
    (continuous_const.sub ((continuous_finsetSum _ fun j _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_apply j))).mul continuous_const)).add
      continuous_const
  -- Step 1: Bound `∑_{l ≤ N} closedNBCount l k * x^l ≤ (1 - x^2) * ∫ θ, (1 / D θ) ∂(μk k)`
  have hstep1 : ∑ l ∈ Finset.range (N + 1), (closedNBCount l k : ℝ) * x ^ l ≤
      (1 - x ^ 2) * ∫ θ, (1 / D θ) ∂(μk k) := by
    -- For every `M ≥ max N 2`, integrate `sum_A_nb_telescope` over `μk k` and let `M → ∞`!
    have hM_bound : ∀ M : ℕ, max N 2 ≤ M →
        ∑ l ∈ Finset.range (N + 1), (closedNBCount l k : ℝ) * x ^ l ≤
          (1 - x ^ 2) * (∫ θ, (1 / D θ) ∂(μk k)) +
            (2 * K * x * (1 + x) / ((1 - x) * (1 - q * x))) * (q * x) ^ M := by
      intro M hM
      have hNM : N ≤ M := le_trans (le_max_left _ _) hM
      have hM2 : 2 ≤ M := le_trans (le_max_right _ _) hM
      have hle_NM : ∑ l ∈ Finset.range (N + 1), (closedNBCount l k : ℝ) * x ^ l ≤
          ∑ l ∈ Finset.range (M + 1), (closedNBCount l k : ℝ) * x ^ l :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
          (fun _ _ _ => by positivity)
      have htel : ∀ θ : Fin k → ℝ,
          ∑ l ∈ Finset.range (M + 1), A_nb l k θ * (x : ℂ) ^ l =
            ((1 - x ^ 2 : ℝ) : ℂ) * ((1 / D θ : ℝ) : ℂ) +
              (-A_nb (M + 1) k θ * (x : ℂ) ^ (M + 1) +
                (q : ℂ) * A_nb M k θ * (x : ℂ) ^ (M + 2)) / (D θ : ℂ) := by
        intro θ
        have h1 := sum_A_nb_telescope (by omega : 1 ≤ k) M hM2 θ x
        have hqcast : ((2 * k - 1 : ℕ) : ℂ) = (q : ℂ) := by
          dsimp [q, K]
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
          push_cast; ring
        have hDcast : (1 - (gCos k θ : ℂ) * (x : ℂ) + ((2 * k - 1 : ℕ) : ℂ) * (x : ℂ) ^ 2) =
            (D θ : ℂ) := by
          rw [hqcast]; dsimp [D]; push_cast; ring
        dsimp only at h1
        rw [hDcast, hqcast] at h1
        have hD0 : (D θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hD_pos θ).ne'
        apply mul_left_cancel₀ hD0
        rw [h1, mul_add]
        have hterm1 : (D θ : ℂ) * (((1 - x ^ 2 : ℝ) : ℂ) * ((1 / D θ : ℝ) : ℂ)) =
            1 - (x : ℂ) ^ 2 := by
          push_cast; field_simp [hD0]
        rw [hterm1, mul_div_cancel₀ _ hD0]
        ring
      have hA_int : ∀ l : ℕ, Integrable (fun θ => A_nb l k θ) (μk k) := fun l => by
        have hcont : Continuous (fun θ => A_nb l k θ) :=
          continuous_finsetSum _ fun L _ => by
            simp_rw [eWalk_eq_prod_coord]
            exact continuous_finsetProd _ fun j _ =>
              Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_apply j)))
        exact Integrable.of_bound hcont.aestronglyMeasurable (nbCount l k : ℝ)
          (Eventually.of_forall fun θ => norm_A_nb_le (by omega) l θ)
      have hDinv_int : Integrable (fun θ => (1 / D θ : ℝ)) (μk k) :=
        Integrable.of_bound (continuous_const.div hD_cont fun θ => (hD_pos θ).ne').aestronglyMeasurable
          (1 / ((1 - x) * (1 - q * x)))
          (Eventually.of_forall fun θ => by
            rw [Real.norm_of_nonneg (div_nonneg zero_le_one (hD_pos θ).le)]
            exact one_div_le_one_div_of_le hc_pos (hD_lb θ))
      let R : (Fin k → ℝ) → ℂ := fun θ =>
        (-A_nb (M + 1) k θ * (x : ℂ) ^ (M + 1) +
          (q : ℂ) * A_nb M k θ * (x : ℂ) ^ (M + 2)) / (D θ : ℂ)
      have hR_norm : ∀ θ, ‖R θ‖ ≤ (2 * K * x * (1 + x) / ((1 - x) * (1 - q * x))) * (q * x) ^ M := by
        intro θ
        dsimp [R]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hD_pos θ).le]
        have hnum : ‖-A_nb (M + 1) k θ * (x : ℂ) ^ (M + 1) +
            (q : ℂ) * A_nb M k θ * (x : ℂ) ^ (M + 2)‖ ≤
            2 * K * x * (1 + x) * (q * x) ^ M := by
          calc ‖-A_nb (M + 1) k θ * (x : ℂ) ^ (M + 1) +
                (q : ℂ) * A_nb M k θ * (x : ℂ) ^ (M + 2)‖
              ≤ ‖-A_nb (M + 1) k θ * (x : ℂ) ^ (M + 1)‖ +
                ‖(q : ℂ) * A_nb M k θ * (x : ℂ) ^ (M + 2)‖ := norm_add_le _ _
            _ = ‖A_nb (M + 1) k θ‖ * x ^ (M + 1) + q * ‖A_nb M k θ‖ * x ^ (M + 2) := by
                simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real,
                  Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg hq_pos.le]
            _ ≤ (nbCount (M + 1) k : ℝ) * x ^ (M + 1) + q * (nbCount M k : ℝ) * x ^ (M + 2) := by
                gcongr
                · exact norm_A_nb_le (by omega) (M + 1) θ
                · exact norm_A_nb_le (by omega) M θ
            _ = 2 * K * x * (1 + x) * (q * x) ^ M := by
                rw [nbCount_succ_eq k (by omega) (M + 1) (by omega),
                  nbCount_succ_eq k (by omega) M (by omega)]
                have hqnat : ((2 * k - 1 : ℕ) : ℝ) = q := by
                  dsimp [q, K]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
                push_cast
                rw [hqnat]
                have hMsub : M - 1 + 1 = M := by omega
                have hpowq : q * q ^ (M - 1) = q ^ M := by
                  rw [← pow_succ', hMsub]
                calc 2 * K * q ^ M * x ^ (M + 1) + q * (2 * K * q ^ (M - 1)) * x ^ (M + 2)
                    = 2 * K * q ^ M * x ^ (M + 1) + 2 * K * (q * q ^ (M - 1)) * x ^ (M + 2) := by ring
                  _ = 2 * K * q ^ M * x ^ (M + 1) + 2 * K * q ^ M * x ^ (M + 2) := by rw [hpowq]
                  _ = 2 * K * x * (1 + x) * (q * x) ^ M := by rw [mul_pow]; ring
        calc ‖-A_nb (M + 1) k θ * (x : ℂ) ^ (M + 1) + (q : ℂ) * A_nb M k θ * (x : ℂ) ^ (M + 2)‖ / D θ
            ≤ (2 * K * x * (1 + x) * (q * x) ^ M) / ((1 - x) * (1 - q * x)) :=
              div_le_div₀ (by positivity) hnum hc_pos (hD_lb θ)
          _ = (2 * K * x * (1 + x) / ((1 - x) * (1 - q * x))) * (q * x) ^ M := by ring
      have hR_cont : Continuous R := by
        have hAc : ∀ l, Continuous (fun θ => A_nb l k θ) := fun l =>
          continuous_finsetSum _ fun L _ => by
            simp_rw [eWalk_eq_prod_coord]
            exact continuous_finsetProd _ fun j _ =>
              Complex.continuous_exp.comp (continuous_const.mul
                (Complex.continuous_ofReal.comp (continuous_apply j)))
        exact (((hAc (M + 1)).neg.mul continuous_const).add
          ((continuous_const.mul (hAc M)).mul continuous_const)).div
          (Complex.continuous_ofReal.comp hD_cont) (fun θ => Complex.ofReal_ne_zero.mpr (hD_pos θ).ne')
      have hR_int : Integrable R (μk k) :=
        Integrable.of_bound hR_cont.aestronglyMeasurable
          ((2 * K * x * (1 + x) / ((1 - x) * (1 - q * x))) * (q * x) ^ M)
          (Eventually.of_forall hR_norm)
      have hint_eq : ∫ θ, (∑ l ∈ Finset.range (M + 1), A_nb l k θ * (x : ℂ) ^ l) ∂(μk k) =
          ((1 - x ^ 2 : ℝ) : ℂ) * ((∫ θ, (1 / D θ : ℝ) ∂(μk k) : ℝ) : ℂ) + ∫ θ, R θ ∂(μk k) := by
        have heq_f : (fun θ => ∑ l ∈ Finset.range (M + 1), A_nb l k θ * (x : ℂ) ^ l) =
            fun θ => ((1 - x ^ 2 : ℝ) : ℂ) * ((1 / D θ : ℝ) : ℂ) + R θ := funext htel
        have hterm1_int : Integrable (fun θ => ((1 - x ^ 2 : ℝ) : ℂ) * ((1 / D θ : ℝ) : ℂ)) (μk k) :=
          (hDinv_int.ofReal).const_mul _
        rw [heq_f, integral_add hterm1_int hR_int, integral_const_mul]
        congr 2
        exact Complex.ofRealCLM.integral_comp_comm hDinv_int
      have hLHS_int : ∫ θ, (∑ l ∈ Finset.range (M + 1), A_nb l k θ * (x : ℂ) ^ l) ∂(μk k) =
          ((∑ l ∈ Finset.range (M + 1), (closedNBCount l k : ℝ) * x ^ l : ℝ) : ℂ) := by
        rw [MeasureTheory.integral_finsetSum _ (fun l _ => (hA_int l).mul_const _)]
        push_cast
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_mul_const, integral_A_nb_μk]
      rw [hLHS_int] at hint_eq
      have hre := congrArg Complex.re hint_eq
      simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
        mul_zero, sub_zero] at hre
      have hR_re : (∫ θ, R θ ∂(μk k)).re ≤
          (2 * K * x * (1 + x) / ((1 - x) * (1 - q * x))) * (q * x) ^ M := by
        calc (∫ θ, R θ ∂(μk k)).re
            ≤ ‖∫ θ, R θ ∂(μk k)‖ := Complex.re_le_norm _
          _ ≤ ∫ θ, ‖R θ‖ ∂(μk k) := norm_integral_le_integral_norm _
          _ ≤ ∫ _θ, (2 * K * x * (1 + x) / ((1 - x) * (1 - q * x))) * (q * x) ^ M ∂(μk k) :=
              integral_mono hR_int.norm (integrable_const _) hR_norm
          _ = (2 * K * x * (1 + x) / ((1 - x) * (1 - q * x))) * (q * x) ^ M := by simp
      linarith
    have htend : Tendsto (fun M : ℕ =>
        (1 - x ^ 2) * (∫ θ, (1 / D θ) ∂(μk k)) +
          (2 * K * x * (1 + x) / ((1 - x) * (1 - q * x))) * (q * x) ^ M)
        atTop (𝓝 ((1 - x ^ 2) * (∫ θ, (1 / D θ) ∂(μk k)))) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hqx_lt1).const_mul _)
    exact ge_of_tendsto htend (eventually_atTop.mpr ⟨max N 2, hM_bound⟩)
  -- Step 2: Bound `∫ θ, (1 / D θ) ∂(μk k) ≤ (1 / (1 + q * x^2)) * (K * ∫_{Ioi 0} (e^{-u} I_0(u))^k)`
  have hstep2 : ∫ θ, (1 / D θ) ∂(μk k) ≤
      (1 / (1 + q * x ^ 2)) * (K * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * I0 u) ^ k) := by
    let α : ℝ := 2 * K * x / (1 + q * x ^ 2)
    have hdenom_pos : 0 < 1 + q * x ^ 2 := by positivity
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_lt1 : α < 1 := by
      dsimp [α]
      rw [div_lt_one hdenom_pos]
      have h1 : 1 - 2 * K * x + q * x ^ 2 = (1 - x) * (1 - q * x) := by dsimp [q]; ring
      linarith
    let c : (Fin k → ℝ) → ℝ := fun θ => (∑ j : Fin k, Real.cos (θ j)) / K
    have hc_le1 : ∀ θ, |c θ| ≤ 1 := fun θ => by
      dsimp [c]
      rw [abs_div, abs_of_pos hKpos, div_le_one hKpos]
      calc |∑ j : Fin k, Real.cos (θ j)|
          ≤ ∑ j : Fin k, |Real.cos (θ j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ => Real.abs_cos_le_one (θ j)
        _ = K := by simp [K]
    have hD_fac : ∀ θ, 1 / D θ = (1 / (1 + q * x ^ 2)) * (1 / (1 - α * c θ)) := by
      intro θ
      have h1 : D θ = (1 + q * x ^ 2) * (1 - α * c θ) := by
        dsimp [D, α, c, gCos]
        have hsum2 : ∑ j : Fin k, 2 * Real.cos (θ j) = 2 * ∑ j : Fin k, Real.cos (θ j) := by
          rw [Finset.mul_sum]
        rw [hsum2]
        field_simp [hdenom_pos.ne', hKpos.ne']
        ring
      rw [h1, one_div_mul_one_div]
    simp_rw [hD_fac]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    -- Now prove `∫ θ, (1 / (1 - α * c θ)) ∂(μk k) ≤ K * ∫_{Ioi 0} (exp (-u) * I0 u) ^ k` via Tonelli!
    have h1mc_pos : ∀ θ, 0 < 1 - α * c θ := fun θ => by
      have := (abs_le.mp (hc_le1 θ)).2
      nlinarith
    have h1mc_int : Integrable (fun θ => 1 / (1 - α * c θ)) (μk k) := by
      have hccont : Continuous c :=
        (continuous_finsetSum _ fun j _ => Real.continuous_cos.comp (continuous_apply j)).div_const K
      exact Integrable.of_bound
        (continuous_const.div (continuous_const.sub (continuous_const.mul hccont))
          fun θ => (h1mc_pos θ).ne').aestronglyMeasurable
        (1 / (1 - α))
        (Eventually.of_forall fun θ => by
          rw [Real.norm_of_nonneg (div_nonneg zero_le_one (h1mc_pos θ).le)]
          refine one_div_le_one_div_of_le (by linarith) ?_
          have := (abs_le.mp (hc_le1 θ)).2
          nlinarith)
    -- Pass to `ENNReal.ofReal` and apply `lintegral_lintegral_swap`!
    have hLHS_nn : 0 ≤ ∫ θ, 1 / (1 - α * c θ) ∂(μk k) :=
      integral_nonneg fun θ => div_nonneg zero_le_one (h1mc_pos θ).le
    have hRHS_nn : 0 ≤ K * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * I0 u) ^ k :=
      mul_nonneg hKpos.le (setIntegral_nonneg measurableSet_Ioi fun u _ =>
        pow_nonneg (mul_nonneg (Real.exp_pos _).le (I0_nonneg u)) k)
    rw [← ENNReal.ofReal_le_ofReal_iff hRHS_nn]
    rw [ofReal_integral_eq_lintegral_ofReal h1mc_int
      (Eventually.of_forall fun θ => div_nonneg zero_le_one (h1mc_pos θ).le)]
    let F : (Fin k → ℝ) → ℝ → ℝ := fun θ t =>
      Real.exp (-t) * ∏ j : Fin k, Real.exp ((α * t / K) * Real.cos (θ j))
    have hF_eq : ∀ θ t, F θ t = Real.exp (-((1 - α * c θ) * t)) := fun θ t => by
      dsimp [F, c]
      rw [← Real.exp_sum, ← Real.exp_add]
      congr 1
      rw [← Finset.mul_sum]
      field_simp [hKpos.ne']
      ring
    have hinner_t : ∀ θ, ENNReal.ofReal (1 / (1 - α * c θ)) =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (F θ t) := fun θ => by
      have hexp_int : IntegrableOn (fun t : ℝ => Real.exp (-((1 - α * c θ) * t))) (Set.Ioi 0) :=
        (integrableOn_Ioi_pow_mul_exp_neg (h1mc_pos θ) 0).congr_fun (fun _ _ => by simp) measurableSet_Ioi
      rw [← integral_Ioi_exp_neg_mul (h1mc_pos θ),
        ofReal_integral_eq_lintegral_ofReal hexp_int
          (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      refine lintegral_congr fun t => ?_
      rw [hF_eq]
    simp_rw [hinner_t]
    have hF_meas : AEMeasurable (Function.uncurry fun θ t => ENNReal.ofReal (F θ t))
        ((μk k).prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      have hcont : Continuous (fun p : (Fin k → ℝ) × ℝ => F p.1 p.2) :=
        (Real.continuous_exp.comp continuous_snd.neg).mul
          (continuous_finsetProd _ fun j _ =>
            Real.continuous_exp.comp
              (((continuous_const.mul continuous_snd).div_const K).mul
                (Real.continuous_cos.comp ((continuous_apply j).comp continuous_fst))))
      exact (ENNReal.continuous_ofReal.comp hcont).aemeasurable
    rw [lintegral_lintegral_swap hF_meas]
    have hinner_θ : ∀ t : ℝ, 0 < t →
        ∫⁻ θ, ENNReal.ofReal (F θ t) ∂(μk k) ≤
          ENNReal.ofReal (Real.exp (-t) * (I0 (t / K)) ^ k) := by
      intro t ht
      have hF_int : Integrable (fun θ => F θ t) (μk k) := by
        have hcont : Continuous (fun θ => F θ t) :=
          continuous_const.mul (continuous_finsetProd _ fun j _ =>
            Real.continuous_exp.comp (continuous_const.mul
              (Real.continuous_cos.comp (continuous_apply j))))
        exact Integrable.of_bound hcont.aestronglyMeasurable
          (Real.exp (-t) * (Real.exp (α * t / K)) ^ k)
          (Eventually.of_forall fun θ => by
            dsimp [F]
            rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
              (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))]
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            calc ∏ j : Fin k, Real.exp ((α * t / K) * Real.cos (θ j))
                ≤ ∏ _j : Fin k, Real.exp (α * t / K) :=
                  Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun j _ =>
                    Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) (Real.cos_le_one _))
              _ = (Real.exp (α * t / K)) ^ k := by simp)
      rw [← ofReal_integral_eq_lintegral_ofReal hF_int (Eventually.of_forall fun θ => by
        dsimp [F]; exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [F]
      rw [integral_const_mul, μk, MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (_j : Fin k) (u : ℝ) => Real.exp ((α * t / K) * Real.cos u))]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      exact pow_le_pow_left₀ (I0_nonneg _)
        (I0_mono (by positivity) (by
          rw [div_le_div_iff_of_pos_right hKpos]
          nlinarith)) k
    have hle_lint : ∫⁻ t in Set.Ioi (0 : ℝ), (∫⁻ θ, ENNReal.ofReal (F θ t) ∂(μk k)) ≤
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t) * (I0 (t / K)) ^ k) :=
      setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hinner_θ)
    refine hle_lint.trans ?_
    -- Change of variable `t = K * u` for the RHS integral!
    have hRHS_eq : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * (I0 (t / K)) ^ k =
        K * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * I0 u) ^ k := by
      have hsub := MeasureTheory.integral_comp_mul_left_Ioi
        (fun t : ℝ => Real.exp (-t) * (I0 (t / K)) ^ k) 0 hKpos
      simp only [mul_zero, smul_eq_mul] at hsub
      have hsimp : (fun u : ℝ => Real.exp (-(K * u)) * (I0 (K * u / K)) ^ k) =
          fun u : ℝ => (Real.exp (-u) * I0 u) ^ k := by
        ext u
        rw [mul_div_cancel_left₀ _ hKpos.ne', mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      rw [hsimp] at hsub
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ hKpos.ne', one_mul]
    have hRHS_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * (I0 (t / K)) ^ k) (Set.Ioi 0) := by
      have hmeas_fn : Measurable (fun t : ℝ => Real.exp (-t) * (I0 (t / K)) ^ k) := by
        have hcomp : Measurable (fun t : ℝ => (Real.exp (-(t / K)) * I0 (t / K)) ^ k) :=
          (exp_neg_mul_I0_measurable.comp (measurable_id.div_const K)).pow_const k
        have heq : (fun t : ℝ => (Real.exp (-(t / K)) * I0 (t / K)) ^ k) =
            fun t : ℝ => Real.exp (-t) * (I0 (t / K)) ^ k := by
          ext t; rw [mul_pow, ← Real.exp_nat_mul]; congr 2; field_simp [hKpos.ne']; dsimp [K]; ring
        rwa [heq] at hcomp
      have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 (2 * K) ∪ Set.Ioi (2 * K) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 2 * K)).symm
      rw [hsplit]
      refine IntegrableOn.union ?_ ?_
      · have hfin : volume (Set.Ioc (0 : ℝ) (2 * K)) < ⊤ := by
          rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
        refine IntegrableOn.of_bound hfin hmeas_fn.aestronglyMeasurable 1 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have heq : Real.exp (-t) * (I0 (t / K)) ^ k = (Real.exp (-(t / K)) * I0 (t / K)) ^ k := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; dsimp [K]; field_simp [hKpos.ne']
        rw [heq]
        have hnn : 0 ≤ Real.exp (-(t / K)) * I0 (t / K) :=
          mul_nonneg (Real.exp_pos _).le (I0_nonneg _)
        have hle1 : Real.exp (-(t / K)) * I0 (t / K) ≤ 1 := by
          calc Real.exp (-(t / K)) * I0 (t / K) ≤ Real.exp (-0) * I0 0 :=
                exp_neg_mul_I0_anti (div_nonneg ht.1.le hKpos.le)
            _ = 1 := by simp [I0]
        rw [Real.norm_of_nonneg (pow_nonneg hnn k)]
        exact pow_le_one₀ hnn hle1
      · have hdom : IntegrableOn (fun t : ℝ => (K ^ (K / 2)) * t ^ (-(K / 2))) (Set.Ioi (2 * K)) :=
          (integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)).const_mul _
        refine hdom.mono' hmeas_fn.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := lt_trans (by positivity) ht
        have heq : Real.exp (-t) * (I0 (t / K)) ^ k = (Real.exp (-(t / K)) * I0 (t / K)) ^ k := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; dsimp [K]; field_simp [hKpos.ne']
        rw [heq]
        have hnn : 0 ≤ Real.exp (-(t / K)) * I0 (t / K) :=
          mul_nonneg (Real.exp_pos _).le (I0_nonneg _)
        rw [Real.norm_of_nonneg (pow_nonneg hnn k)]
        calc (Real.exp (-(t / K)) * I0 (t / K)) ^ k
            ≤ (1 / Real.sqrt (t / K)) ^ k :=
              pow_le_pow_left₀ hnn (exp_neg_mul_I0_le_inv_sqrt (div_pos ht_pos hKpos)) k
          _ = K ^ (K / 2) * t ^ (-(K / 2)) := by
              rw [one_div, inv_pow, Real.sqrt_div ht_pos.le, div_pow, inv_div,
                Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                ← Real.rpow_natCast (K ^ (1 / 2 : ℝ)) k, ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) k,
                ← Real.rpow_mul hKpos.le, ← Real.rpow_mul ht_pos.le,
                div_eq_mul_inv, ← Real.rpow_neg ht_pos.le]
              congr 2 <;> (dsimp [K]; ring)
    rw [← hRHS_eq, ofReal_integral_eq_lintegral_ofReal hRHS_int
      (Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (pow_nonneg (I0_nonneg _) k))]
  calc ∑ l ∈ Finset.range (N + 1), (closedNBCount l k : ℝ) * x ^ l
      ≤ (1 - x ^ 2) * ∫ θ, (1 / D θ) ∂(μk k) := hstep1
    _ ≤ (1 - x ^ 2) * ((1 / (1 + q * x ^ 2)) *
          (K * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * I0 u) ^ k)) :=
        mul_le_mul_of_nonneg_left hstep2 (by nlinarith)
    _ = ((1 - x ^ 2) / (1 + q * x ^ 2)) *
          (K * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * I0 u) ^ k) := by ring

/-! ### Section 8: Lower bound on `C k` and final Kesten asymptotic -/

lemma exists_saw_le_const_mul_pow {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hCr : C k < r) (hr : 0 < r) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ m : ℕ, (f m k : ℝ) ≤ C₀ * r ^ m := by
  have hev : ∀ᶠ m : ℕ in atTop, (f m k : ℝ) ^ (1 / (m : ℝ)) < r :=
    (tendsto_C k hk).eventually (Iio_mem_nhds hCr)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hev
  let C₀ : ℝ := 1 + ∑ m ∈ Finset.range (max M₀ 1), (f m k : ℝ) / r ^ m
  have hC₀_ge1 : 1 ≤ C₀ := by
    dsimp [C₀]
    have : 0 ≤ ∑ m ∈ Finset.range (max M₀ 1), (f m k : ℝ) / r ^ m :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith
  refine ⟨C₀, by linarith, fun m => ?_⟩
  by_cases hm : m < max M₀ 1
  · have hle : (f m k : ℝ) / r ^ m ≤ C₀ := by
      dsimp [C₀]
      have hsingle := Finset.single_le_sum (f := fun i => (f i k : ℝ) / r ^ i)
        (fun i _ => by positivity) (Finset.mem_range.mpr hm)
      linarith
    exact (div_le_iff₀ (pow_pos hr m)).mp hle
  · have hmM : M₀ ≤ m := by omega
    have h1 : (f m k : ℝ) ^ (1 / (m : ℝ)) ≤ r := (hM₀ m hmM).le
    have h2 : (f m k : ℝ) ≤ r ^ m := by
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) h1 hmpos.le
      rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hmpos.ne', Real.rpow_one,
        Real.rpow_natCast] at hpow
      exact hpow
    nlinarith [pow_pos hr m]

lemma nb_partial_sum_gt {k : ℕ} (hk : 1 ≤ k) {K₀ x ε : ℝ} (hK₀ : 0 < K₀) (hε : 0 < ε)
    (hx_eq : x = 1 / (2 * (k : ℝ) - 1) - ε)
    (hx_gt : 1 / (2 * (2 * (k : ℝ) - 1)) ≤ x)
    (hε_le : ε ≤ 1 / (8 * (2 * (k : ℝ) - 1) * (K₀ + 1)))
    {N : ℕ} (hqxN : ((2 * (k : ℝ) - 1) * x) ^ N ≤ 1 / 2) :
    K₀ < ∑ n ∈ Finset.range (N + 1), (nbCount n k : ℝ) * x ^ n := by
  set K : ℝ := (k : ℝ)
  set q : ℝ := 2 * K - 1
  have hK1 : (1 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hx1 : x < 1 / q := by dsimp [q]; linarith
  have hqx1 : q * x < 1 := by rwa [mul_comm, ← lt_div_iff₀ hq_pos]
  have hsplit : ∑ n ∈ Finset.range (N + 1), (nbCount n k : ℝ) * x ^ n =
      1 + 2 * K * x * ∑ j ∈ Finset.range N, (q * x) ^ j := by
    rw [Finset.sum_range_succ', nbCount_zero]
    simp only [Nat.cast_one, pow_zero, mul_one]
    rw [add_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [nbCount_succ_eq k hk (j + 1) (by omega)]
    have hqnat : ((2 * k - 1 : ℕ) : ℝ) = q := by
      dsimp [q, K]; rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
    simp only [Nat.add_sub_cancel]
    push_cast
    rw [hqnat, mul_pow, pow_succ]
    ring
  rw [hsplit, geom_sum_eq hqx1.ne]
  have hgeom : ((q * x) ^ N - 1) / (q * x - 1) = (1 - (q * x) ^ N) / (1 - q * x) := by
    have h1 : q * x - 1 = -(1 - q * x) := by ring
    have h2 : (q * x) ^ N - 1 = -(1 - (q * x) ^ N) := by ring
    rw [h1, h2, neg_div_neg_eq]
  rw [hgeom]
  have h1mqx : 1 - q * x = q * ε := by rw [hx_eq]; field_simp [hq_pos.ne']; ring
  have h2kx : 1 / 2 ≤ 2 * K * x := by
    have h1 : 2 * K * (1 / (2 * q)) = K / q := by field_simp [hq_pos.ne']
    have h2 : 1 / 2 ≤ K / q := by rw [div_le_div_iff₀ (by norm_num) hq_pos]; dsimp [q]; linarith
    have h3 := mul_le_mul_of_nonneg_left hx_gt (by positivity : (0 : ℝ) ≤ 2 * K)
    linarith
  have hqε_le : q * ε ≤ 1 / (8 * (K₀ + 1)) := by
    calc q * ε ≤ q * (1 / (8 * q * (K₀ + 1))) := mul_le_mul_of_nonneg_left hε_le hq_pos.le
      _ = 1 / (8 * (K₀ + 1)) := by field_simp [hq_pos.ne', (show K₀ + 1 ≠ 0 by linarith)]
  have hterm_ge : 2 * (K₀ + 1) ≤ 2 * K * x * ((1 - (q * x) ^ N) / (1 - q * x)) := by
    rw [h1mqx, mul_div_assoc', le_div_iff₀ (mul_pos hq_pos hε)]
    have hnum : (1 / 4 : ℝ) ≤ 2 * K * x * (1 - (q * x) ^ N) := by nlinarith
    have h1 : 2 * (K₀ + 1) * (q * ε) ≤ 2 * (K₀ + 1) * (1 / (8 * (K₀ + 1))) :=
      mul_le_mul_of_nonneg_left hqε_le (by linarith)
    have h2 : 2 * (K₀ + 1) * (1 / (8 * (K₀ + 1))) = 1 / 4 := by
      field_simp [show K₀ + 1 ≠ 0 by linarith]; ring
    linarith
  linarith

lemma saw_geom_sum_le {k N : ℕ} {C₀ r x Q W y η : ℝ}
    (hC₀ : 0 < C₀) (hr : 0 < r) (hx : 0 < x) (hQ_nn : 0 ≤ Q) (hW : 0 < W)
    (hQ_le_W : Q ≤ W) (hxQ : x * Q ≤ y) (hry : r * y ≤ η) (hη_pos : 0 < η) (hη_lt1 : η < 1)
    (hf : ∀ m : ℕ, (f m k : ℝ) ≤ C₀ * r ^ m) :
    ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * x ^ m * Q ^ (m + 1) ≤ W * C₀ / (1 - η) := by
  have hy_nn : 0 ≤ y := le_trans (mul_nonneg hx.le hQ_nn) hxQ
  calc ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * x ^ m * Q ^ (m + 1)
      = Q * ∑ m ∈ Finset.range (N + 1), (f m k : ℝ) * (x * Q) ^ m := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [pow_succ, mul_pow]; ring
    _ ≤ W * ∑ m ∈ Finset.range (N + 1), (C₀ * r ^ m) * y ^ m := by
        refine mul_le_mul hQ_le_W (Finset.sum_le_sum fun m _ => ?_)
          (Finset.sum_nonneg fun _ _ => by positivity) hW.le
        exact mul_le_mul (hf m) (pow_le_pow_left₀ (mul_nonneg hx.le hQ_nn) hxQ m)
          (pow_nonneg (mul_nonneg hx.le hQ_nn) m) (by positivity)
    _ = W * C₀ * ∑ m ∈ Finset.range (N + 1), (r * y) ^ m := by
        rw [mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by rw [mul_pow]; ring
    _ ≤ W * C₀ * ∑ m ∈ Finset.range (N + 1), η ^ m := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => ?_) (by positivity)
        exact pow_le_pow_left₀ (mul_nonneg hr.le hy_nn) hry m
    _ = W * C₀ * ((1 - η ^ (N + 1)) / (1 - η)) := by
        rw [geom_sum_eq hη_lt1.ne]
        congr 1
        have h1 : η - 1 = -(1 - η) := by ring
        have h2 : η ^ (N + 1) - 1 = -(1 - η ^ (N + 1)) := by ring
        rw [h1, h2, neg_div_neg_eq]
    _ ≤ W * C₀ / (1 - η) := by
        have h1 : 1 - η ^ (N + 1) ≤ 1 := by linarith [pow_nonneg hη_pos.le (N + 1)]
        have h2 : (1 - η ^ (N + 1)) / (1 - η) ≤ 1 / (1 - η) :=
          div_le_div_of_nonneg_right h1 (by linarith)
        calc W * C₀ * ((1 - η ^ (N + 1)) / (1 - η))
            ≤ W * C₀ * (1 / (1 - η)) := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = W * C₀ / (1 - η) := by rw [mul_one_div]

lemma C_ge_of_watson {k : ℕ} (hk : 50 ≤ k) {W : ℝ} (hW_pos : 0 < W)
    (hW : (k : ℝ) * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) * I0 u) ^ k ≤ W) :
    (2 * (k : ℝ) - 1) / (((2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1)) * W) ≤ C k := by
  set q : ℝ := 2 * (k : ℝ) - 1
  have hK50 : (50 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_gt2 : 2 < q := by dsimp [q]; linarith
  set L : ℝ := q / (((q - 1) / q) * W)
  have hL_pos : 0 < L := div_pos hq_pos (mul_pos (div_pos (by linarith) hq_pos) hW_pos)
  suffices hgoal : L ≤ C k by
    have hq1 : q - 1 = 2 * (k : ℝ) - 2 := by dsimp [q]; ring
    simpa [L, hq1] using hgoal
  by_contra hlt
  push Not at hlt
  have hC_nn : 0 ≤ C k :=
    ge_of_tendsto' (tendsto_C k (by omega)) fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _
  let r : ℝ := (C k + L) / 2
  have hCr : C k < r := by dsimp [r]; linarith
  have hrL : r < L := by dsimp [r]; linarith
  have hr_pos : 0 < r := by linarith
  obtain ⟨C₀, hC₀_pos, hf_le⟩ := exists_saw_le_const_mul_pow (by omega : 1 ≤ k) hCr hr_pos
  let φ : ℝ → ℝ := fun x => x * ((1 - x ^ 2) / (1 + q * x ^ 2)) * W
  have hφ_at : φ (1 / q) = 1 / L := by
    dsimp [φ, L]
    have hq1 : q - 1 ≠ 0 := by linarith
    field_simp [hq_pos.ne', hW_pos.ne', hq1]
    ring
  let η : ℝ := (1 + r / L) / 2
  have hrL_lt1 : r / L < 1 := (div_lt_one hL_pos).mpr hrL
  have hrL_lt_η : r / L < η := by dsimp [η]; linarith
  have hη_lt1 : η < 1 := by dsimp [η]; linarith
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hφ_cont : ContinuousAt (fun x => r * φ x) (1 / q) := by
    refine continuousAt_const.mul ((continuousAt_id.mul
      ((continuousAt_const.sub (continuousAt_id.pow 2)).div
        (continuousAt_const.add (continuousAt_const.mul (continuousAt_id.pow 2)))
        (ne_of_gt (by positivity : (0 : ℝ) < 1 + q * (1 / q) ^ 2)))).mul continuousAt_const)
  have hδ_ex : ∃ δ > 0, ∀ x : ℝ, |x - 1 / q| < δ → r * φ x < η := by
    have hval : r * φ (1 / q) < η := by rw [hφ_at, one_div, ← div_eq_mul_inv]; exact hrL_lt_η
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hφ_cont.eventually (Iio_mem_nhds hval))
    exact ⟨δ, hδ, fun x hx => hball (by simpa [Real.dist_eq] using hx)⟩
  obtain ⟨δ, hδ, hδ_prop⟩ := hδ_ex
  let K₀ : ℝ := W * C₀ / (1 - η)
  have hK₀_pos : 0 < K₀ := div_pos (mul_pos hW_pos hC₀_pos) (by linarith)
  let ε : ℝ := min (δ / 2) (min (1 / (2 * q)) (1 / (8 * q * (K₀ + 1))))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let x : ℝ := 1 / q - ε
  have hx_gt : 1 / (2 * q) ≤ x := by
    have h1 : ε ≤ 1 / (2 * q) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 1 / q = 2 * (1 / (2 * q)) := by field_simp [hq_pos.ne']
    dsimp [x]; linarith
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx_gt
  have hx1 : x < 1 / q := by dsimp [x]; linarith
  have hrφ_le : r * φ x ≤ η := (hδ_prop x (by
    have h1 : ε ≤ δ / 2 := min_le_left _ _
    rw [show x - 1 / q = -ε by dsimp [x]; ring, abs_neg, abs_of_pos hε_pos]
    linarith)).le
  have hqx0 : 0 < q * x := mul_pos hq_pos hx0
  have hqx1 : q * x < 1 := by rwa [mul_comm, ← lt_div_iff₀ hq_pos]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hqx0.le hqx1).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  let N : ℕ := max N₀ 1
  have hqxN : (q * x) ^ N ≤ 1 / 2 := (hN₀ N (le_max_left _ _)).le
  let Q := ∑ l ∈ Finset.range (N + 1), (closedNBCount l k : ℝ) * x ^ l
  have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun _ _ => by positivity
  have hx_lt1 : x < 1 := lt_trans hx1 ((div_lt_one hq_pos).mpr (by linarith))
  have hQ_le_φ : Q ≤ ((1 - x ^ 2) / (1 + q * x ^ 2)) * W :=
    (closedNB_sum_le hk N hx0 hx1).trans
      (mul_le_mul_of_nonneg_left hW (div_nonneg (by nlinarith) (by positivity)))
  have hQ_le_W : Q ≤ W := by
    have hfac : (1 - x ^ 2) / (1 + q * x ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [sq_nonneg x]
    exact hQ_le_φ.trans (mul_le_of_le_one_left hW_pos.le hfac)
  have hxQ : x * Q ≤ φ x := by
    dsimp [φ]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hQ_le_φ hx0.le
  have hRHS := saw_geom_sum_le (k := k) (N := N) hC₀_pos hr_pos hx0 hQ_nn hW_pos hQ_le_W hxQ
    hrφ_le hη_pos hη_lt1 hf_le
  have hLHS := nb_partial_sum_gt (by omega : 1 ≤ k) hK₀_pos hε_pos rfl hx_gt
    ((min_le_right _ _).trans (min_le_right _ _)) hqxN
  have hmain := nb_sum_le_saw_mul_closed (k := k) N hx0.le
  linarith

lemma C_lower_bound {k : ℕ} (hk : 50 ≤ k) :
    2 * (k : ℝ) - 1 - 1 / (2 * (k : ℝ)) - 20 / (k : ℝ) ^ 2 ≤ C k := by
  set K : ℝ := (k : ℝ)
  have hK50 : (50 : ℝ) ≤ K := by dsimp [K]; exact_mod_cast hk
  have hKpos : 0 < K := by linarith
  have h2K1_pos : 0 < 2 * K - 1 := by linarith
  have hW_pos : 0 < 1 + 1 / (2 * K) + 3 / (4 * K ^ 2) + 8 / K ^ 3 := by positivity
  refine le_trans ?_ (C_ge_of_watson hk hW_pos (watson_le hk))
  rw [le_div_iff₀ (mul_pos (div_pos (by linarith) h2K1_pos) hW_pos)]
  have hdiff : (2 * K - 1) - (2 * K - 1 - 1 / (2 * K) - 20 / K ^ 2) *
      (((2 * K - 2) / (2 * K - 1)) * (1 + 1 / (2 * K) + 3 / (4 * K ^ 2) + 8 / K ^ 3)) =
      (88 * K ^ 4 + 214 * K ^ 3 + 10 * K ^ 2 + 2256 * K - 2560) /
        (8 * K ^ 5 * (2 * K - 1)) := by
    field_simp [hKpos.ne', h2K1_pos.ne']
    ring
  have hnonneg : 0 ≤ (2 * K - 1) - (2 * K - 1 - 1 / (2 * K) - 20 / K ^ 2) *
      (((2 * K - 2) / (2 * K - 1)) * (1 + 1 / (2 * K) + 3 / (4 * K ^ 2) + 8 / K ^ 3)) := by
    rw [hdiff]
    apply div_nonneg _ (by positivity)
    have hK2 : 0 ≤ K ^ 2 := sq_nonneg K
    have hK3 : 0 ≤ K ^ 3 := pow_nonneg hKpos.le 3
    have hK4 : 0 ≤ K ^ 4 := pow_nonneg hKpos.le 4
    linarith
  linarith

theorem kesten_asymptotic : OMA.R_erdos_528_R3.H2 := by
  rw [OMA.R_erdos_528_R3.H2, Asymptotics.isBigO_iff]
  refine ⟨20, ?_⟩
  filter_upwards [eventually_ge_atTop 50] with k hk
  have hKpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hup := card_no4_upper (k := k) (by omega)
  have hlo := C_lower_bound hk
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2)]
  rw [abs_le]
  have h20 : 20 * (1 / (k : ℝ) ^ 2) = 20 / (k : ℝ) ^ 2 := by ring
  have hhalf : 1 / (2 * (k : ℝ) ^ 2) ≤ 20 / (k : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hKpos 2]
  constructor <;> linarith

end OMA.Erdos528H2

theorem OMA.solution : OMA.R_erdos_528_R3.H2 :=
  OMA.Erdos528H2.kesten_asymptotic
