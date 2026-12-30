import OMAReductions.R_mo_421790_R1
import Mathlib

-- Credit: @bigdegenenergy

-- The step assumes that X is empty, but a probability measure needs a nonempty space.
theorem OMA.solution : OMA.R_mo_421790_R1.H2 := by
  intro X _ _ _ _ _ T μ hμ hX _ _
  exact absurd (MeasureTheory.nonempty_of_isProbabilityMeasure μ) hX
