import OMAStatements.S_oeis_a147299
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a147299.main := by
  intro n hn
  have hne : (Finset.Ioo 0 n).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ hne (OMA.S_oeis_a147299.radAt n)
  refine ⟨⟨m, by simpa using hm, ?_⟩, ?_⟩
  · tauto
  · rintro _ ⟨k, hk, rfl⟩
    unfold OMA.S_oeis_a147299.a
    exact Finset.le_sup (f := OMA.S_oeis_a147299.radAt n) (by simpa using hk)
