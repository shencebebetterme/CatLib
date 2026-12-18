/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 09:35:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeCenterAdjoint

/-! # Projection formulas for a right adjoint to a tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Category
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal] {R : D ⥤ C} (a : F ⊣ R)
namespace TensorFunctor
open MonoidalLeftAction MonoidalOpposite Functor.OplaxLeftLinear

def leftFormula [RightRigidCategory C] (X : C) (V : D) :
    X ⊗ R.obj V ≅ R.obj (F.obj X ⊗ V) := by
  letI := leftAction F
  letI := tensoratorLineator F
  letI := ModuleLineator.strong (C := C) F
  letI := ModuleAdjunction.rightAdjointLax (C := C) a
  exact ModuleLineator.iso R X (Xᘁ) V

@[reassoc] theorem leftFormula_counit [RightRigidCategory C] (X : C) (V : D) :
    F.map (leftFormula a X V).hom ≫ a.counit.app (F.obj X ⊗ V) =
      δ F X (R.obj V) ≫ F.obj X ◁ a.counit.app V := by
  let := leftAction F
  let := tensoratorLineator F
  let := ModuleLineator.strong (C := C) F
  have eq : δₗ F X (R.obj V) = δ F X (R.obj V) := by
    apply (cancel_epi (μ F X (R.obj V))).mp
    rw [μ_δ]
    exact Functor.LeftLinear.μₗ_comp_δₗ F X _
  exact (ModuleAdjunction.lineator_counit a X V).trans
    (congrArg (· ≫ F.obj X ◁ a.counit.app V) eq)

def rightFormula [LeftRigidCategory C] (V : D) (X : C) :
    R.obj V ⊗ X ≅ R.obj (V ⊗ F.obj X) :=
  (leftFormula (reversedAdjunction a) (mop X) (mop V)).unmop

@[reassoc] theorem rightFormula_counit [LeftRigidCategory C] (V : D) (X : C) :
    F.map (rightFormula a V X).hom ≫ a.counit.app (V ⊗ F.obj X) =
      δ F (R.obj V) X ≫ a.counit.app V ▷ F.obj X :=
  congrArg Quiver.Hom.unmop (leftFormula_counit (reversedAdjunction a) (mop X) (mop V))

variable [RightRigidCategory C]

def project (X : C) : X ⊗ R.obj (𝟙_ D) ≅ R.obj (F.obj X) :=
  leftFormula a X _ ≪≫ R.mapIso (ρ_ _)

@[reassoc] theorem project_counit (X : C) :
    F.map (project a X).hom ≫ a.counit.app (F.obj X) =
      δ F X (R.obj (𝟙_ D)) ≫ F.obj X ◁ a.counit.app (𝟙_ D) ≫ (ρ_ _).hom := by
  simp only [project,Iso.trans_hom,Functor.mapIso_hom,F.map_comp,assoc]
  erw [a.counit.naturality,leftFormula_counit_assoc]
  rfl

end TensorFunctor
end CatLib
