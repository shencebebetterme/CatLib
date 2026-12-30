/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:03:13 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Retracts
public import CatLib.TensorCategory.Condensation.AdjointTensor
public import CatLib.TensorCategory.LocalModule.MapTensorator
public import CatLib.TensorCategory.Module.AdjointTensorator

/-! # The effect of a lax braided right adjoint on local modules

If the image of the left adjoint generates the target under retracts,
the projection formula splits each tensor comparison of the right
adjoint. The functor on modules therefore detects locality.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C}

namespace LocalModules

variable [BraidedCategory C] [BraidedCategory D] [R.LaxBraided]
    (a : F ⊣ R) [a.IsMonoidal] [ProjectionFormula a]
    (dense : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X))) {B : D} [MonObj B]

include a dense in
/-- The equivalence induced by the right adjoint on modules restricts
to an equivalence of local modules. -/
theorem map_isEquivalence_of_adjoint [(RightModules.mapAlgebra R B).IsEquivalence] :
    (map R B).IsEquivalence := by
  let (X : D) : IsSplitEpi (a.counit.app X) :=
    (IsProjectiveRelativeTo.iff_split_counit a).mp
      ((IsProjectiveRelativeTo.iff_retract_free a).mpr (dense X))
  let := a.faithful_R_of_epi_counit_app
  let (X : D) := splitEpi_tensorator_of_retracts a dense X B
  exact map_isEquivalence_of_moduleMap R B

variable [IsCommMonObj B] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local instance : IsCommMonObj (R.obj B) := (R.mapCommMon.obj (CommMon.mk B)).comm

/-- For a separable algebra the comparison on this local-module functor is
braided even without preservation of coequalizers by the right adjoint. -/
@[instance_reducible] def mapBraidedOfAdjoint (src : IsSeparableAlgebraObject B) :
    (map R B).Braided := by
  letI : (RightModules.mapAlgebra R B).Monoidal :=
    RightModules.laxImageMonoidalOfAdjoint a (CommMon.mk B) dense src
  exact mapBraidedOfModuleTensorator R B fun M N =>
    inferInstanceAs (IsIso (μ (RightModules.mapAlgebra R B) M.obj N.obj))

end LocalModules
end CatLib
