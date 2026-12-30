/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Projection

/-! # Naturality of the right projection formula in the target variable -/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory Limits MonoidalCategory Category Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [LeftRigidCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]
    {R : D ⥤ C} (a : F ⊣ R)

@[reassoc] theorem rightFormula_natural_left {X Y : D} (q : X ⟶ Y) (V : C) :
    R.map q ▷ V ≫ (rightFormula a Y V).hom =
      (rightFormula a X V).hom ≫ R.map (q ▷ F.obj V) := by
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm,Adjunction.homEquiv_counit,
    Adjunction.homEquiv_counit, F.map_comp,assoc,rightFormula_counit,rightFormula_counit,
    ← δ_natural_left_assoc,← comp_whiskerRight,assoc,← comp_whiskerRight]
  erw [a.counit.naturality]
  rfl

end CatLib.TensorFunctor
