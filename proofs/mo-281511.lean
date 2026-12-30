import OMAStatements.S_mo_281511

namespace OMA.S_mo_281511

open CategoryTheory Category Simplicial MonoidalCategory CartesianMonoidalCategory
  Opposite SimplicialCategory MonoidalClosed

universe u v

private theorem app_congr {F G : SSet.{v}} {a b : F ⟶ G} (h : a = b)
    (d : SimplexCategoryᵒᵖ) (x : F.obj d) : a.app d x = b.app d x :=
  congrArg (fun t : F ⟶ G => t.app d x) h

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (T : SimplicialTensoring C)

private abbrev tensorObject (X : C) (K : SSet.{v}) : C := (T.tensor.obj X).obj K

private def constantSimplex {X Y : C} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    (sHom X Y).obj d :=
  (eHomEquiv SSet f).app d PUnit.unit

private theorem constantSimplex_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (d : SimplexCategoryᵒᵖ) :
    constantSimplex (f ≫ g) d = (sHomComp X Y Z).app d (constantSimplex f d, constantSimplex g d) :=
  app_congr (eHomEquiv_comp SSet f g) d PUnit.unit

/-- Evaluate the simplicial tensor-hom isomorphism at a simplex of the tensoring set. -/
private noncomputable def tensorEval (X : C) (K : SSet.{v}) (Y : C)
    (d : SimplexCategoryᵒᵖ) (k : K.obj d) (a : (sHom (tensorObject T X K) Y).obj d) :
    (sHom X Y).obj d :=
  ((ihom.ev K).app (sHom X Y)).app d (k, (T.homIso X K Y).hom.app d a)

private theorem tensorAdj_app (X : C) (K : SSet.{v}) (Y : C) (f : tensorObject T X K ⟶ Y)
    (d : SimplexCategoryᵒᵖ) (k : K.obj d) :
    (T.tensorAdjEquiv X K Y f).app d k = tensorEval T X K Y d k (constantSimplex f d) :=
  rfl

private theorem tensorEval_comp (X : C) (K : SSet.{v}) (Y Z : C)
    (d : SimplexCategoryᵒᵖ) (k : K.obj d)
    (a : (sHom (tensorObject T X K) Y).obj d) (b : (sHom Y Z).obj d) :
    tensorEval T X K Z d k ((sHomComp (tensorObject T X K) Y Z).app d (a, b)) =
      (sHomComp X Y Z).app d (tensorEval T X K Y d k a, b) := by
  have hn := app_congr (T.homIso_natural_right X K Y Z) d (a, b)
  change (T.homIso X K Z).hom.app d ((sHomComp (tensorObject T X K) Y Z).app d (a, b)) =
    (postComp K X Y Z).app d ((T.homIso X K Y).hom.app d a, b) at hn
  unfold tensorEval
  rw [hn]
  unfold postComp
  exact app_congr (whiskerLeft_curry_ihom_ev_app K (sHom X Z)
    ((α_ K (sHom K (sHom X Y)) (sHom Y Z)).inv ≫
      ((ihom.ev K).app (sHom X Y) ▷ sHom Y Z) ≫ sHomComp X Y Z)) d
    (k, ((T.homIso X K Y).hom.app d a, b))

private theorem tensorAdj_right (X : C) (K : SSet.{v}) {Y Z : C}
    (f : tensorObject T X K ⟶ Y) (g : Y ⟶ Z) (d : SimplexCategoryᵒᵖ) (k : K.obj d) :
    (T.tensorAdjEquiv X K Z (f ≫ g)).app d k =
      (sHomComp X Y Z).app d ((T.tensorAdjEquiv X K Y f).app d k, constantSimplex g d) := by
  rw [tensorAdj_app, constantSimplex_comp, tensorEval_comp, tensorAdj_app]

private theorem tensorAdj_left {X Y Z : C} (f : X ⟶ Y) (K : SSet.{v}) (g : tensorObject T Y K ⟶ Z)
    (d : SimplexCategoryᵒᵖ) (k : K.obj d) :
    (T.tensorAdjEquiv X K Z ((T.tensor.map f).app K ≫ g)).app d k =
      (sHomComp X Y Z).app d (constantSimplex f d, (T.tensorAdjEquiv Y K Z g).app d k) := by
  rw [tensorAdj_app,constantSimplex_comp]
  exact congrArg (fun w => ((ihom.ev K).app (sHom X Z)).app d (k,w))
    (app_congr (T.homIso_natural_left f K Z) d (constantSimplex g d))

private theorem tensorAdj_middle (X : C) {K L : SSet.{v}} (φ : K ⟶ L) {Z : C}
    (g : tensorObject T X L ⟶ Z) (d : SimplexCategoryᵒᵖ) (k : K.obj d) :
    (T.tensorAdjEquiv X K Z ((T.tensor.obj X).map φ ≫ g)).app d k =
      (T.tensorAdjEquiv X L Z g).app d (φ.app d k) := by
  rw [tensorAdj_app,constantSimplex_comp]
  exact congrArg (fun w => ((ihom.ev K).app (sHom X Z)).app d (k,w))
    (app_congr (T.homIso_natural_middle X φ Z) d (constantSimplex g d))

private theorem assocHomEquiv_app (X : C) (K L : SSet.{v}) (Z : C)
    (f : tensorObject T (tensorObject T X K) L ⟶ Z) (d : SimplexCategoryᵒᵖ) (p : (K ⊗ L).obj d) :
    (T.tensorAdjEquiv X (K ⊗ L) Z (T.assocHomEquiv X K L Z f)).app d p =
      tensorEval T X K Z d p.1 ((T.tensorAdjEquiv (tensorObject T X K) L Z f).app d p.2) := by
  let e := T.tensorAdjEquiv X (K ⊗ L) Z
  change (e (e.symm (uncurry
    (𝟙 L ≫ T.tensorAdjEquiv (tensorObject T X K) L Z f ≫ (T.homIso X K Z).hom)))).app d p = _
  rw [Equiv.apply_symm_apply, Category.id_comp]
  rfl

private theorem assocHom_app (X : C) (K L : SSet.{v}) (Z : C)
    (f : tensorObject T (tensorObject T X K) L ⟶ Z) (d : SimplexCategoryᵒᵖ) (p : (K ⊗ L).obj d) :
    (T.tensorAdjEquiv X (K ⊗ L) Z (T.assocHom X K L ≫ f)).app d p =
      tensorEval T X K Z d p.1 ((T.tensorAdjEquiv (tensorObject T X K) L Z f).app d p.2) := by
  rw [tensorAdj_right, SimplicialTensoring.assocHom, assocHomEquiv_app]
  conv_rhs => rw [← Category.id_comp f, tensorAdj_right, tensorEval_comp]

end OMA.S_mo_281511

open OMA.S_mo_281511 CategoryTheory Category Simplicial MonoidalCategory
  CartesianMonoidalCategory Opposite SimplicialCategory MonoidalClosed in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_mo_281511.main := by
  intro C _ _ T X Y Z n f g
  let K : SSet := Δ[n]
  let d := op ⦋n⦌
  let k : K.obj d := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  let f' := (T.simplexEquiv X Y n).symm f
  let g' := (T.simplexEquiv Y Z n).symm g
  let diag : K ⟶ K ⊗ K := lift (𝟙 K) (𝟙 K)
  change (T.tensorAdjEquiv X K Z
      ((T.tensor.obj X).map diag ≫ T.assocHom X K K ≫ (T.tensor.map f').app K ≫ g')).app d k =
    (sHomComp X Y Z).app d (f, g)
  have hdiag : diag.app d k = (k, k) := rfl
  have hf : (T.tensorAdjEquiv X K Y f').app d k = f := (T.simplexEquiv X Y n).apply_symm_apply f
  have hg : (T.tensorAdjEquiv Y K Z g').app d k = g := (T.simplexEquiv Y Z n).apply_symm_apply g
  rw [tensorAdj_middle, assocHom_app, hdiag]
  change tensorEval T X K Z d k
      ((T.tensorAdjEquiv (tensorObject T X K) K Z ((T.tensor.map f').app K ≫ g')).app d k) = _
  rw [tensorAdj_left, tensorEval_comp, ← tensorAdj_app, hf, hg]

