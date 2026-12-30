import OMAStatements.S_arxiv_2210_09447

open OMA.S_arxiv_2210_09447 Finset

-- The same five degree-six generators as in the original counterexample.
private def G : Finset (Fin 7 → ℕ) :=
  {![2,2,2,0,0,0,0], ![0,0,0,6,0,0,0], ![0,0,0,0,6,0,0],
   ![0,0,0,0,0,6,0], ![0,0,0,0,0,0,6]}

private def M := G.biUnion Iic

private lemma mem (u) : u ∈ M ↔ ∃ w ∈ G, u ≤ w := by simp [M]

set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2210_09447.main) := by
  intro h
  have deg : ∀ w ∈ G, monDeg w = 6 := by decide +kernel
  have pure : IsPureOrderIdeal M 6 := by
    refine ⟨⟨0, by decide +kernel⟩, ?_, ?_, ?_, by decide +kernel⟩
    · intro u hu v hv
      obtain ⟨w,hw,e⟩ := (mem u).mp hu
      exact (mem v).mpr ⟨w,hw,hv.trans e⟩
    · intro u hu
      obtain ⟨w,hw,e⟩ := (mem u).mp hu
      exact (sum_le_sum fun i _ => e i).trans_eq (deg w hw)
    · intro u hu
      obtain ⟨w,hw,e⟩ := (mem u).mp hu
      exact ⟨w,(mem w).mpr ⟨w,hw,le_rfl⟩,e,deg w hw⟩
  exact absurd (h 7 6 M pure 5 (by decide) (by decide)) (by decide +kernel)
