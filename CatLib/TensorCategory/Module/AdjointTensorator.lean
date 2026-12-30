/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:00:22 +08:00
-/
module

public import CatLib.TensorCategory.Module.AdjointImage

/-! # Epimorphic tensorators of monoidal right adjoints

The projection formula gives an epimorphism criterion on generators.
A coequalizer presentation of the target supplies such generators even
without a hypothesis of exactness on all epimorphisms.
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

include a in
/-- Preservation and reflection of coequalizers suffice. The particular
epimorphism needed is the image of the counit presentation. -/
theorem TensorFunctor.epi_tensorator_of_preservesCoequalizers
    [PreservesColimitsOfShape WalkingParallelPair R]
    [ReflectsColimitsOfShape WalkingParallelPair R]
    (X Y : D) [PreservesColimitsOfShape WalkingParallelPair (tensorRight Y)] :
    Epi (μ R X Y) := by
  have : Epi (R.map (a.counit.app X ▷ Y)) := epi_of_isColimit_cofork
    (isColimitCoforkMapOfIsColimit (tensorRight Y ⋙ R) _ (MonadAlgebras.counitPresentation a X))
  exact epi_of_epi_fac (tensorator_factorization a (a.counit.app X) Y)

end Tensorator
end CatLib
