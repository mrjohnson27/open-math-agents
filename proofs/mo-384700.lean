import OMAStatements.S_mo_384700
import Mathlib

open OMA.S_mo_384700

theorem OMA.words_sum : ∀ n : ℕ, ∀ w ∈ words n, w.sum = n
  | 0 => by simp [words]
  | 1 => by simp [words]
  | n + 2 => by
    intro w hw
    simp only [words, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simp [OMA.words_sum (n+1) v hv]; omega
    · simp [OMA.words_sum n v hv]; omega

theorem OMA.pc_rec (t : ℂ) (n : ℕ) :
    partitionCoeff t (n + 2) =
      (1 - t / ((n : ℂ) + 2) ^ 2) *
        (partitionCoeff t (n + 1) + (1 - t) * partitionCoeff t n) := by
  unfold partitionCoeff
  rw [words]
  simp only [List.map_append, List.map_map, List.sum_append]
  rw [mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1 <;> congr 1 <;> apply List.map_congr_left <;> intro w hw <;>
    simp only [Function.comp, wordWeight, OMA.words_sum _ w hw] <;> push_cast <;> ring

theorem OMA.ident (t ρ μ s : ℂ) (ht : t ≠ 1) (h1 : ρ + μ = 1) (h2 : ρ * μ = t - 1)
    (hs : s ^ 2 = t) (n : ℕ) :
    partitionCoeff t n =
        ρ ^ n * heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n ∧
      partitionCoeff t (n + 1) =
        ρ ^ (n + 1) * heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 (n + 1) := by
  have hρ : ρ ≠ 0 := by
    rintro rfl
    apply ht
    linear_combination -h2
  have hμ : μ ≠ 0 := by
    rintro rfl
    apply ht
    linear_combination -h2
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [partitionCoeff, words, wordWeight,
        heunCoeff]
    · simp [partitionCoeff, words, wordWeight,
        heunCoeff]
      field_simp
      linear_combination h2
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    refine ⟨hB, ?_⟩
    rw [OMA.pc_rec, hA, hB, heunCoeff]
    have hN : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
    have hN' : (n : ℂ) + 1 + 1 ≠ 0 := by rw [add_assoc]; norm_num; exact hN
    field_simp
    grind only

theorem OMA.pc_one : ∀ n : ℕ, partitionCoeff 1 (n + 1) = 0
  | 0 => by simp [partitionCoeff, words,
      wordWeight]
  | n + 1 => by
    show partitionCoeff 1 (n + 2) = 0
    rw [OMA.pc_rec, OMA.pc_one n]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_384700.main := by
  refine ⟨?_, ?_⟩
  · intro n
    cases n with
    | zero => simp [partitionCoeff, words,
        wordWeight]
    | succ n => simp [OMA.pc_one n]
  · intro t ρ μ s ht h1 h2 hs n
    exact (OMA.ident t ρ μ s ht h1 h2 hs n).1
