import OMAReductions.R_Erdos917_erdos_917_parts_ii_R2

namespace OMA.R_Erdos917_erdos_917_parts_ii_R2_H1_R1

open Filter
open scoped Classical

/-- Finite counting lemma: the lost edges correspond bijectively to the
neighbors of the erased vertex in S. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n),
    v ∈ S → ((G.edgeSet ∩ {e | ∀ w ∈ e, w ∈ S}).ncard : ℝ) =
      ((G.edgeSet ∩ {e | ∀ w ∈ e, w ∈ S.erase v}).ncard : ℝ) + ((S.filter (G.Adj v)).card : ℝ)

/-- Structural core: exclude induced subgraphs whose minimum degree exceeds
half their order by a positive fraction of the ambient order. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), Erdos917.IsKCritical G 6 →
      ∀ S : Finset (Fin n), S.Nonempty →
        ∃ v ∈ S, ((S.filter (G.Adj v)).card : ℝ) ≤ (S.card : ℝ) / 2 + δ * n

theorem main : H1 → H2 → OMA.R_Erdos917_erdos_917_parts_ii_R2.H1 := by
  intro erase low ε hε
  filter_upwards [low (ε / 2) (by positivity),
    eventually_ge_atTop (⌈1 / ε⌉₊ : ℕ)] with n hn hn'
  have hlarge : 1 ≤ (n : ℝ) * ε := by
    apply (div_le_iff₀ hε).mp
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn')
  refine le_trans (b := (↑⌊(1 / 4 + ε) * (n : ℝ) ^ 2⌋₊ : ℝ)) ?_ (Nat.floor_le (by positivity))
  apply Nat.cast_le.mpr
  unfold Erdos917.f
  apply csSup_le'
  rintro m ⟨G, hG, rfl⟩
  apply Nat.le_floor
  have bound (S : Finset (Fin n)) :
      ((G.edgeSet ∩ {e | ∀ w ∈ e, w ∈ S}).ncard : ℝ) ≤ (S.card : ℝ) ^ 2 / 4 + ε * n * S.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hs
      · have he : (G.edgeSet ∩ {e | ∀ w ∈ e, w ∈ (∅ : Finset (Fin n))}) = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          intro e h
          induction e using Sym2.inductionOn with
          | _ a b => exact Finset.notMem_empty a (h.2 a (by simp))
        rw [he]
        simp
      obtain ⟨v, hv, hd⟩ := hn G hG S hs
      have hi := ih (S.erase v) (Finset.erase_ssubset hv)
      rw [Finset.card_erase_of_mem hv, Nat.cast_sub (Finset.card_pos.mpr hs), Nat.cast_one] at hi
      rw [erase n G S v hv]
      linarith
  have hu := bound Finset.univ
  simp at hu
  linarith

end OMA.R_Erdos917_erdos_917_parts_ii_R2_H1_R1
