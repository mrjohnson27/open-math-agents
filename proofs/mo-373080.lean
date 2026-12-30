import OMAStatements.S_mo_373080

open CategoryTheory Matrix OMA.S_mo_373080
open scoped BigOperators

private theorem chart_comp_inverse {J : Type*} [Groupoid J] {o : J} (η : ∀ x, o ⟶ x)
    (x y z : J) (a h : o ⟶ o) :
    inv ((chart η x z).symm a) ≫ (chart η x y).symm h = (chart η z y).symm (inv a ≫ h) := by
  simp [chart, Groupoid.inv_comp, Category.assoc]

private theorem convolution_chart {J : Type*} [Groupoid J] [Fintype J]
    [∀ x y : J, Fintype (x ⟶ y)] {o : J} (η : ∀ x, o ⟶ x)
    (F G : ArrowFunction J) (x y : J) (h : o ⟶ o) :
    chartEntries η (groupoidConvolution F G) x y h =
      ∑ z : J, loopConvolution (chartEntries η F x z) (chartEntries η G z y) h := by
  unfold chartEntries groupoidConvolution loopConvolution
  apply Finset.sum_congr rfl
  intro z _
  apply Fintype.sum_equiv (chart η x z)
  intro a
  simp only [Equiv.symm_apply_apply]
  rw [← chart_comp_inverse, Equiv.symm_apply_apply]

private noncomputable def leftMultiply {J : Type*} [Groupoid J] {o : J} (g : o ⟶ o) : (o ⟶ o) ≃ (o ⟶ o) where
  toFun h := g ≫ h
  invFun h := inv g ≫ h
  left_inv h := by simp [Category.assoc]
  right_inv h := by simp [Category.assoc]

private theorem loop_fourier_mul {J : Type*} [Groupoid J] {o : J} [Fintype (o ⟶ o)]
    {k : ℕ} (ρ : (o ⟶ o) → Matrix (Fin k) (Fin k) ℂ)
    (hρ : ∀ a b, ρ (a ≫ b) = ρ a * ρ b) (f g : (o ⟶ o) → ℂ) :
    (∑ h : o ⟶ o, loopConvolution f g h • ρ h) =
      (∑ a : o ⟶ o, f a • ρ a) * (∑ b : o ⟶ o, g b • ρ b) := by
  calc
    _ = ∑ a : o ⟶ o, ∑ h : o ⟶ o, (f a * g (inv a ≫ h)) • ρ h := by
      simp_rw [loopConvolution, Finset.sum_smul]
      exact Finset.sum_comm
    _ = ∑ a : o ⟶ o, ∑ b : o ⟶ o, (f a * g b) • ρ (a ≫ b) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Fintype.sum_equiv (leftMultiply a).symm _ _ fun h => by
        simp [leftMultiply, Category.assoc]
    _ = _ := by
      simp_rw [Finset.sum_mul, Finset.mul_sum, hρ, smul_mul_assoc, mul_smul_comm, smul_smul]

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_373080.main := by
  refine ⟨?_, ?_⟩
  · intro J _ _ _ o η
    refine ⟨?_,convolution_chart η,?_,?_⟩
    · constructor
      · intro F G h
        funext x y f
        have he := congrFun (congrFun (congrFun h x) y) ((chart η x y) f)
        simpa [chartEntries] using he
      · intro T
        refine ⟨fun x y f => T x y ((chart η x y) f), ?_⟩
        funext x y f
        simp [chartEntries]
    · intro k ρ hρ F G x y
      unfold groupoidFourier
      simp_rw [convolution_chart, Finset.sum_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      exact loop_fourier_mul ρ hρ _ _
    · intro hLoop F G x y
      letI : Unique (o ⟶ o) := ⟨⟨𝟙 o⟩, fun g => hLoop.elim g (𝟙 o)⟩
      rw [convolution_chart]
      apply Finset.sum_congr rfl
      intro z _
      have hDefault : (default : o ⟶ o) = 𝟙 o := hLoop.elim _ _
      simp [loopConvolution, hDefault]
  · intro E _ S T hc
    have h (n : ℕ) : ∀ R : Finset E, R.card = T.card → (R \ T).card = n →
        Relation.ReflTransGen switchStep R T := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro R hCard hn
        by_cases hSub : R ⊆ T
        · have he := Finset.eq_of_subset_of_card_le hSub hCard.ge
          subst R
          rfl
        · have hNSub : ¬T ⊆ R := fun hRev => hSub (Finset.Subset.antisymm hRev
            (Finset.eq_of_subset_of_card_le hRev hCard.le).symm.subset ▸ Finset.Subset.rfl)
          obtain ⟨a, haR, haT⟩ : ∃ a ∈ R, a ∉ T := by grind
          obtain ⟨b, hbT, hbR⟩ : ∃ b ∈ T, b ∉ R := by grind
          let Q := insert b (R.erase a)
          have hStep : switchStep R Q := ⟨a, haR, b, hbR, rfl⟩
          have hQcard : Q.card = T.card := by
            rw [show Q = _ from rfl, Finset.card_insert_of_notMem (fun h => hbR (Finset.mem_of_mem_erase h))]
            simpa [hCard] using Finset.card_erase_add_one haR
          have hDiff : Q \ T = (R \ T).erase a := by aesop
          have hLt : (Q \ T).card < n := by grind
          exact (Relation.ReflTransGen.single hStep).trans (ih _ hLt Q hQcard rfl)
    exact h _ S hc rfl
