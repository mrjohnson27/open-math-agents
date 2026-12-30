import OMAStatements.S_mo_185812

-- Reduction mo-185812.R1 of Faithful and weakly-mixing representations of Property (T) groups in relation to left regular rep
-- Credit: @adavidzh

namespace OMA.R_mo_185812_R1
open OMA.S_mo_185812
open scoped InnerProductSpace

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] [Infinite G], Nonempty G → HasPropertyT G →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : G →* unitary (H →L[ℂ] H)),
        Function.Injective π ∧ IsWeaklyMixingRep π ∧ ¬ IsWeaklyContainedInRegular π

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Countable G] [Infinite G], ¬ Nonempty G → HasPropertyT G →
      ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : G →* unitary (H →L[ℂ] H)),
        Function.Injective π ∧ IsWeaklyMixingRep π ∧ ¬ IsWeaklyContainedInRegular π

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_185812.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 _inst2 _inst3
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 _inst2 _inst3 hc
  · exact @h2 G _inst1 _inst2 _inst3 hc

end OMA.R_mo_185812_R1
