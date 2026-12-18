/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:54:06 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Projection

/-! # A right adjoint determines a left adjoint by rigidity -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace TensorFunctor
variable [RigidCategory C] [RigidCategory D]

omit [RigidCategory D] in
@[reassoc] theorem rightFormula_natural (V : D) {X Z : C} (f : X ⟶ Z) :
    R.obj V ◁ f ≫ (rightFormula a V Z).hom =
    (rightFormula a V X).hom ≫ R.map (V ◁ F.map f) := by
  apply (a.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,
    F.map_comp,F.map_comp,assoc,assoc,rightFormula_counit]
  erw [a.counit.naturality,rightFormula_counit_assoc,← δ_natural_right_assoc,whisker_exchange]
  rfl

def leftHom (Y : D) (X : C) : ((R.obj (ᘁY))ᘁ ⟶ X) ≃ (Y ⟶ F.obj X) :=
  (Iso.homCongr (ρ_ _).symm (Iso.refl _)).trans <|
    (tensorLeftHomEquiv _ (R.obj (ᘁY)) _ _).trans <|
      (Iso.homCongr (Iso.refl _) (rightFormula a (ᘁY) X)).trans <|
        (a.homEquiv _ _).symm.trans <|
          (Iso.homCongr (εIso F).symm (Iso.refl _)).trans <|
            (tensorLeftHomEquiv _ (ᘁY) Y _).symm.trans <|
              Iso.homCongr (ρ_ _) (Iso.refl _)

theorem leftHom_naturality (Y : D) (X Z : C) (f : X ⟶ Z) (g : (R.obj (ᘁY))ᘁ ⟶ X) :
    leftHom a Y Z (g ≫ f) = leftHom a Y X g ≫ F.map f := by
  simp only [leftHom, Equiv.trans_apply, Iso.homCongr_apply,Iso.refl_inv,Iso.refl_hom,
    id_comp,comp_id, Iso.symm_inv,assoc]
  rw [← assoc _ g,tensorLeftHomEquiv_naturality,assoc,rightFormula_natural,← assoc,
    Adjunction.homEquiv_naturality_right_symm]
  rw [← assoc (εIso F).hom]
  apply congrArg ((ρ_ Y).inv ≫ ·)
  apply (tensorLeftHomEquiv _ (ᘁY) Y _).injective
  simp only [Equiv.apply_symm_apply,tensorLeftHomEquiv_naturality, assoc]

def leftFromRight : Σ L, L ⊣ F :=
  ⟨Adjunction.leftAdjointOfEquiv (leftHom a) (leftHom_naturality a),
    Adjunction.adjunctionOfEquivLeft (leftHom a) (leftHom_naturality a)⟩

end TensorFunctor
end CatLib
