import OMAStatements.S_mo_160050
import Mathlib

open OMA.S_mo_160050

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_160050.main := by
  refine ⟨by simp [Fintype.card_option, Fintype.card_prod], fun key => ?_⟩
  have hopt : ∀ (i : Fin 91) (c : Fin 5),
      score key (probe none) <
        score key (probe (some (i, c))) ↔
      key (question i) = c.succ := by
    intro i c
    unfold score probe
    dsimp only
    rw [← sum_erase_add _ _ (mem_univ (question i)),
        ← sum_erase_add _ _ (mem_univ (question i))]
    have e : ∑ x ∈ univ.erase (question i),
        (if Function.update (fun _ => (0 : Fin 6)) (question i) c.succ x = key x then 1 else 0) =
        ∑ x ∈ univ.erase (question i), (if (0 : Fin 6) = key x then 1 else 0) := by
      refine sum_congr rfl fun x hx => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hx)]
    simp only [e, Nat.add_lt_add_iff_left, Function.update_self]
    split_ifs with h g <;> simp_all [eq_comm]
    exact Fin.succ_ne_zero c (g.trans h.symm)
  have hdec : ∀ j : Fin 100, j.val < 91 →
      decode (fun p => score key (probe p)) j = key j := by
    intro j hj
    unfold decode
    rw [dif_pos hj]
    dsimp only
    split
    · rename_i h
      exact ((hopt _ _).mp (mem_filter.mp (min'_mem _ h)).2).symm
    · rename_i h
      by_contra hk
      obtain ⟨c0, hc0⟩ := Fin.exists_succ_eq_of_ne_zero (Ne.symm hk)
      exact h ⟨c0, mem_filter.mpr ⟨mem_univ _, (hopt _ _).mpr hc0.symm⟩⟩
  refine lt_of_lt_of_le (show 90 < ∑ j : Fin 100, if j.val < 91 then 1 else 0 by decide) ?_
  refine sum_le_sum fun j _ => ?_
  by_cases h : j.val < 91
  · simp [h, hdec j h]
  · simp [h]
