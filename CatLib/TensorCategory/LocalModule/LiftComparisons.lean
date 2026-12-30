/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:53:22 +08:00
-/
module

public import CatLib.TensorCategory.LocalModule.Map
public import CatLib.TensorCategory.LocalModule.Restriction

/-! # Forgetting the comparisons of local module functors

The lifted tensorators recover the original lax tensorators after the
relative tensor quotient. For restriction the unit is the algebra map,
and for extension by a braided functor the unit is the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory Limits
open Functor.LaxMonoidal
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    {A : C} [MonObj A] [IsCommMonObj A]

section Restriction
variable {B : C} [MonObj B] [IsCommMonObj B] (f : A ⟶ B) [IsMonHom f] [IsIso f]

theorem forget_restrictScalars_unit :
    letI := restrictScalarsBraided f
    (forget A).map (ε (restrictScalars f)) = f := by
  let := restrictScalarsForgetLaxMonoidal f
  change unitHom (restrictScalars f) = f
  rw [unitHom]
  change (λ_ A).inv ≫ ε (forget B) ▷ A ≫ B ◁ f ≫ (MonObj.mul (X := B)) = f
  rw [forget_ε]
  change (λ_ A).inv ≫ (MonObj.one (X := B)) ▷ A ≫ B ◁ f ≫ (MonObj.mul (X := B)) = f
  rw [← whisker_exchange_assoc, MonObj.one_mul, leftUnitor_naturality, Iso.inv_hom_id_assoc]

theorem forget_restrictScalars_tensor (M N : LocalModules B) :
    letI := restrictScalarsBraided f
    μ (forget A) ((restrictScalars f).obj M) ((restrictScalars f).obj N) ≫
      (forget A).map (μ (restrictScalars f) M N) = μ (forget B) M N := by
  let := restrictScalarsForgetLaxMonoidal f
  rw [forget_tensorator]
  exact (isLaxLift_restrictScalars f).tensorπ_tensorIso M N

variable {W : Type*} [Category* W] [MonoidalCategory W] (R : W ⥤ LocalModules B) [R.Monoidal]

theorem forget_comp_restrictScalars_unit :
    letI := restrictScalarsBraided f
    (forget A).map (ε (R ⋙ restrictScalars f)) = f ≫ (forget B).map (ε R) := by
  let := restrictScalarsBraided f
  change (forget A).map (ε (restrictScalars f) ≫ (restrictScalars f).map (ε R)) = _
  rw [Functor.map_comp,forget_restrictScalars_unit]
  rfl

theorem forget_comp_restrictScalars_tensor (M N : W) :
    letI := restrictScalarsBraided f
    μ ((R ⋙ restrictScalars f) ⋙ forget A) M N = μ (R ⋙ forget B) M N := by
  let := restrictScalarsBraided f
  change μ (forget A) ((restrictScalars f).obj (R.obj M)) ((restrictScalars f).obj (R.obj N)) ≫
      (forget A).map (μ (restrictScalars f) (R.obj M) (R.obj N) ≫
        (restrictScalars f).map (μ R M N)) =
    μ (forget B) (R.obj M) (R.obj N) ≫ (forget B).map (μ R M N)
  rw [Functor.map_comp,←Category.assoc,forget_restrictScalars_tensor]
  rfl

end Restriction

variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D]
    [HasCoequalizers D]
    [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (F : C ⥤ D) [F.Braided] (sep : IsSeparableAlgebraObject A)

theorem forget_map_unit :
    letI := mapBraided F sep
    (forget (F.obj A)).map (ε (map F A)) = 𝟙 (F.obj A) := by
  change unitHom (map F A) = 𝟙 (F.obj A)
  rw [unitHom,compOne_map]
  change (λ_ (F.obj A)).inv ≫ MonObj.one ▷ F.obj A ≫ MonObj.mul = 𝟙 _
  rw [MonObj.one_mul,Iso.inv_hom_id]

theorem forget_map_tensor (M N : LocalModules A) :
    letI := mapBraided F sep
    μ (forget (F.obj A)) ((map F A).obj M) ((map F A).obj N) ≫
      (forget (F.obj A)).map (μ (map F A) M N) = μ (forget A ⋙ F) M N := by
  rw [forget_tensorator]
  exact (isLaxLift_map F sep).tensorπ_tensorIso M N

end CatLib.LocalModules
