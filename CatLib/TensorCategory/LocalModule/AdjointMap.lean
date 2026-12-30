/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:03:13 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Retracts
public import CatLib.TensorCategory.Condensation.AdjointTensor
public import CatLib.TensorCategory.LocalModule.MapTensorator

/-! # The effect of a lax braided right adjoint on local modules

If the image of the left adjoint generates the target under retracts,
the projection formula splits each tensor comparison of the right
adjoint. The functor on modules therefore detects locality.
-/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor Idempotents
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C}

section Tensorator
variable [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal] [ProjectionFormula a]

include a in
/-- The projection formula implies split surjectivity of every tensorator
when the image of the left adjoint generates up to retracts. -/
theorem TensorFunctor.splitEpi_tensorator_of_retracts
    (dense : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X))) (X Y : D) :
    IsSplitEpi (μ R X Y) := by
  obtain ⟨Z, ⟨r⟩⟩ := dense X
  refine IsSplitEpi.mk' ⟨R.map (r.i ▷ Y) ≫ inv (projLeft a Z Y) ≫
    (a.unit.app Z ≫ R.map r.r) ▷ R.obj Y, ?_⟩
  rw [Category.assoc, Category.assoc, comp_whiskerRight, Category.assoc,
    μ_natural_left, ← Category.assoc (a.unit.app Z ▷ R.obj Y), ← MonoidalEM.left_eq,
    IsIso.inv_hom_id_assoc, ← R.map_comp, ← comp_whiskerRight, r.retract,
    id_whiskerRight, R.map_id]

end Tensorator

namespace LocalModules

variable [BraidedCategory C] [BraidedCategory D] [R.LaxBraided]
    (a : F ⊣ R) [a.IsMonoidal] [ProjectionFormula a]
    (dense : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X))) {B : D} [MonObj B]

include a dense in
/-- The equivalence induced by the right adjoint on modules restricts
to an equivalence of local modules. -/
theorem map_isEquivalence_of_adjoint [IsIdempotentComplete (RightModules B)]
    (src : IsSeparableAlgebraObject B) (tgt : IsSeparableAlgebraObject (R.obj B)) :
    (map R B).IsEquivalence := by
  let (X : D) : IsSplitEpi (a.counit.app X) :=
    (IsProjectiveRelativeTo.iff_split_counit a).mp
      ((IsProjectiveRelativeTo.iff_retract_free a).mpr (dense X))
  let := a.faithful_R_of_epi_counit_app
  let (X : D) := splitEpi_tensorator_of_retracts a dense X B
  let : (RightModules.mapAlgebra R B).IsEquivalence :=
    RightModules.laxImage_isEquivalence a (Mon.mk B) dense src tgt
  exact map_isEquivalence_of_moduleMap R B

variable [IsCommMonObj B] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0,0} (tensorRight X)]

local instance : IsCommMonObj (R.obj B) := (R.mapCommMon.obj (CommMon.mk B)).comm

/-- The comparison on this specific local-module functor is braided. -/
@[instance_reducible] def mapBraidedOfAdjoint (src : IsSeparableAlgebraObject B) :
    (map R B).Braided := by
  letI : (RightModules.mapAlgebra R B).Monoidal :=
    RightModules.laxImageMonoidalOfAdjoint a (CommMon.mk B) dense src
  exact mapBraidedOfModuleTensorator R B fun M N =>
    inferInstanceAs (IsIso (μ (RightModules.mapAlgebra R B) M.obj N.obj))

end LocalModules
end CatLib
