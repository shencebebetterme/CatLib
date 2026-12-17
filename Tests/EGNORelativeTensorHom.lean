/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:31:46 +08:00
-/
import CatLib.TensorCategory.Module.RelativeTensorNaturality

/-! EGNO 7.8.6(i) and 7.8.24. No braiding, rigidity of the entire category,
or finiteness assumption is used. -/

noncomputable section
open CategoryTheory MonoidalCategory Limits CatLib CatLib.RightModules

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
    (M N : RightModules A) [HasLeftDual N.A]

example : ModObj A (ᘁN.A : C) := dualAction N

variable [HasCoequalizers C]

example : letI := dualAction N
    relativeTensor.Balanced M.action (tensorDualπ M N) := by
  let := dualAction N
  exact relativeTensor.balanced_π M.action

example (X : C) : letI := dualAction N
    (relativeTensor M.action (N := (ᘁN.A : C)) ⟶ X) ≃ (M ⟶ tensorModule A X N) :=
  relativeTensorHomEquiv M N X

example (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (X : C) :
    (tensorDual M N ⟶ X) ≃ₗ[k] (M ⟶ tensorModule A X N) :=
  relativeTensorHomLinearEquiv M N k X

example {M' N' : RightModules A} [HasLeftDual N'.A]
    (f : M ⟶ M') (g : N' ⟶ N) {X Y : C} (z : tensorDual M' N' ⟶ X) (u : X ⟶ Y) :
    relativeTensorHomEquiv M N Y (tensorDualMap f g ≫ z ≫ u) =
      f ≫ relativeTensorHomEquiv M' N' X z ≫ tensorHom A u g :=
  relativeTensorHomEquiv_naturality f g z u

example : tensorDualFunctor N ⊣ MonoidalLeftAction.actionRight C N := tensorDualAdjunction N

#print axioms dualAction
#print axioms balanced_evaluation
#print axioms dualActionMap_naturality
#print axioms balanced_iff_rightLinear
#print axioms relativeTensorHomEquiv
#print axioms relativeTensorHomLinearEquiv
#print axioms π_tensorDualMap
#print axioms tensorDualMap_comp
#print axioms relativeTensorHomEquiv_naturality
#print axioms tensorDualAdjunction
