/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:58:19 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Centralizer.Image
public import CatLib.TensorCategory.ExactSequence.Central.Projection

/-! # Centralizing pairs under a braided tensor adjunction

The projection formula identifies the double braiding against a
right adjoint image. In particular, the right adjoint pulls the
Müger center back to the Müger center.

The proof is extracted from Ce Shen's argument for slightly degenerate
categories in `FusionCategory.SuperWitt.Fullness`.
-/

@[expose] public section
namespace CatLib.TensorFunctor
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false

section
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Braided] {R : D ⥤ C} (a : F ⊣ R)

include a in
/-- If `F(X)` centralizes `V`, then `X` centralizes `R(V)`. -/
theorem centralizes_rightAdjoint [RightRigidCategory C] (X : C) (V : D)
    (h : Centralizes (F.obj X) V) : Centralizes X (R.obj V) := by
  apply (cancel_mono (leftFormula a X V).hom).mp
  rw [Category.id_comp]
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,F.map_comp,Category.assoc,
    leftFormula_counit]
  apply (cancel_epi (μ F X (R.obj V))).mp
  rw [μ_map_doubleBraiding_assoc,μ_δ_assoc,doubleBraiding_naturality_right]
  exact (congrArg (F.obj X ◁ a.counit.app V ≫ ·) h).trans (Category.comp_id _)

include a in
/-- The right adjoint sends the unit to a transparent object. -/
theorem induced_transparent [RightRigidCategory C] (X : C) : Centralizes X (R.obj (𝟙_ D)) :=
  centralizes_rightAdjoint a X _ (Centralizes.unit_left _).symm

end

end CatLib.TensorFunctor
