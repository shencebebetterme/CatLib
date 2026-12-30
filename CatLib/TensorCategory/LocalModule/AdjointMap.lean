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

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Limits TensorFunctor
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C}

section Tensorator
variable [R.LaxMonoidal] (a : F ⊣ R) [a.IsMonoidal] [ProjectionFormula a]

omit [ProjectionFormula a] in
include a in
private theorem tensorator_factorization {Z : C} {X : D} (p : F.obj Z ⟶ X) (Y : D) :
    (a.unit.app Z ≫ R.map p) ▷ R.obj Y ≫ μ R X Y =
      projLeft a Z Y ≫ R.map (p ▷ Y) := by
  rw [comp_whiskerRight, Category.assoc, μ_natural_left,
    ← Category.assoc, ← MonoidalEM.left_eq]

include a in
/-- The projection formula makes the tensorator epic if the right adjoint
is faithful and preserves epimorphisms. -/
theorem TensorFunctor.epi_tensorator_of_adjoint [R.Faithful] [R.PreservesEpimorphisms]
    (X Y : D) [(tensorRight Y).PreservesEpimorphisms] :
    Epi (μ R X Y) := by
  have : Epi (a.counit.app X ▷ Y) :=
    inferInstanceAs (Epi ((tensorRight Y).map (a.counit.app X)))
  exact epi_of_epi_fac (tensorator_factorization a (a.counit.app X) Y)

include a in
/-- The projection formula implies split surjectivity of every tensorator
when the image of the left adjoint generates up to retracts. -/
theorem TensorFunctor.splitEpi_tensorator_of_retracts
    (dense : ∀ Y, ∃ X, Nonempty (Retract Y (F.obj X))) (X Y : D) :
    IsSplitEpi (μ R X Y) := by
  obtain ⟨Z, ⟨r⟩⟩ := dense X
  refine IsSplitEpi.mk' ⟨R.map (r.i ▷ Y) ≫ inv (projLeft a Z Y) ≫
    (a.unit.app Z ≫ R.map r.r) ▷ R.obj Y, ?_⟩
  rw [Category.assoc, Category.assoc, tensorator_factorization a,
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
