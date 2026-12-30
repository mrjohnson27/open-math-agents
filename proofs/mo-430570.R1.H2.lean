import OMAReductions.R_mo_430570_R1

theorem OMA.solution : OMA.R_mo_430570_R1.H2 := by
  intro X _ _ _ hconn _ _ hne
  exact False.elim (hne hconn.toNonempty)
