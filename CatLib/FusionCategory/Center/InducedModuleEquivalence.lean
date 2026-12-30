/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:45:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.InducedModuleTensor
public import CatLib.TensorCategory.ExactSequence.Central.TensorComparison

/-! # The tensor equivalence for the canonical center algebra

If every counit `U I(X) → X` splits, the tensor comparison of central
induction can be checked on objects `U(Z)`. On such objects it is the
projection formula for a free `I(𝟙)`-module. See EGNO, *Tensor Categories*,
Lemma 8.12.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Functor.LaxMonoidal
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory (Center C)]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "H" => TensorFunctor.unitInternalHom a
local notation "L" => TensorFunctor.inducedUnitAlgebra a
local notation "K" => inducedModules a

/-- The projection formula `Z ⊗ I(Y) ≅ I(UZ ⊗ Y)` transposes `UZ ◁ ε_Y`. -/
@[reassoc] theorem inducedLineator_counit (Z : Center C) (Y : C) :
    (ModuleInternalHom.lineator (H) Z Y).hom.f ≫ a.counit.app (Z.1 ⊗ Y) = Z.1 ◁ a.counit.app Y :=
  (TensorFunctor.lineator_counit a Z Y).trans (Category.id_comp _)

/-- The projection formula in adjoint form is `μ_{UZ,Y} ∘ (η_Z ⊗ id)`. -/
theorem inducedLineator_hom (Z : Center C) (Y : C) :
    a.unit.app Z ▷ I.obj Y ≫ inductionTensorator a Z.1 Y = (ModuleInternalHom.lineator (H) Z Y).hom :=
  TensorFunctor.productMap_lineator a Z Y

/-- The free module `Z ⊗ I(𝟙)` identifies with `I(UZ)` by the projection formula. -/
def freeInducedModuleIso (Z : Center C) : (rightModuleMonad (L).X).free.obj Z ≅ (K).obj Z.1 :=
  TensorFunctor.freeIso a Z

/-- Under free induction, the comparison on the generators is the adjunction unit `Z → I(UZ)`. -/
theorem freeInducedModuleIso_unit (Z : Center C) :
    (rightModuleMonad (L).X).η.app Z ≫ (freeInducedModuleIso a Z).hom.f = a.unit.app Z :=
  TensorFunctor.freeIso_unit a Z

section Negative
variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local instance : BraidedCategory (Center C) := reverseBraiding (Center C)
local instance : IsCommMonObj (L).X := inducedUnit_commutative_reverse a
local notation "U" => Monad.forget (rightModuleMonad (Mon.X (TensorFunctor.inducedUnitAlgebra a)))

/-- On free objects the balanced tensor comparison is the projection formula
`Z ⊙ I(Y) ≅ I(UZ ⊗ Y)` conjugated by the free-module tensor isomorphism. -/
theorem isIso_inducedModulesTensorator_free (Z : Center C) (Y : C) :
    IsIso (inducedModulesTensorator a Z.1 Y) := by
  refine TensorFunctor.isIso_tensorator_of_quotient a Z Y _ ?_ ?_
  · rw [RightModules.forget_tensorator]
    have h := ((U).mapIso (RightModules.freeTensorIso (L).X Z ((K).obj Y))).isIso_hom
    change IsIso (RightModules.freeTensorIso (L).X Z ((K).obj Y)).hom.f at h
    rw [RightModules.freeTensorIso_hom] at h
    exact h
  · rw [RightModules.forget_tensorator]
    exact quotient_inducedModulesTensorator a _ Y

/-- If the induction counits split, the functor `V ↦ I(V)` into right
`I(𝟙)`-modules is strong monoidal for the negative product. -/
@[instance_reducible] def inducedModulesMonoidal [∀ X, IsSplitEpi (a.counit.app X)] : (K).Monoidal := by
  letI : (TensorFunctor.modules a).LaxMonoidal := inducedModulesLaxMonoidal a
  letI : IsIso (ε (TensorFunctor.modules a)) := (ModuleInternalHom.comparisonGeneratorIso (H)).isIso_inv
  exact TensorFunctor.monoidalOfSplitCounit a (isIso_inducedModulesTensorator_free a)

end Negative

section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] (B : Type*) [Category* B] [FusionCategory k B]
attribute [local instance] centerRigid

/-- The canonical module equivalence is a tensor equivalence
`B ≃ (Z(B)_{I(𝟙)}, ⊗₋)` via `V ↦ I(V)`. -/
@[instance_reducible] def canonicalAlgebraModulesMonoidal :
    letI := RightModules.negativeMonoidal (canonicalAlgebra k B).X
    (canonicalAlgebraModules k B).toFunctor.Monoidal := by
  let i := FusionCategory.centralInductionAdjunction k B
  letI := RightModules.negativeMonoidal (canonicalAlgebra k B).X
  letI := inducedModulesMonoidal i
  exact Functor.Monoidal.transport (inducedModulesIso i)
end Fusion
end CatLib.FusionCenter
