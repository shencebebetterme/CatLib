/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:11:12 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.LiftComparison
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.ExtensionMonoidal


/-! # The tensorator and unit of the induced functor
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]

open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal
variable (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
local notation "G" => lift k K F
local notation "L" => CategoryTheory.Functor.obj (lift k K F)

variable (k K) in
def liftUnit : 𝟙_ (ModuleObjects k K D) ≅ L (𝟙_ _) :=
  (extension k K D).mapIso (εIso F) ≪≫ freeIso k K F (𝟙_ C)

variable (k K) in
@[reassoc] theorem gen_liftUnit :
    gen k K (𝟙_ D) ≫ hom (liftUnit k K F).hom = ε F ≫ F.map (gen k K (𝟙_ C)) := by
  rw [liftUnit, Iso.trans_hom, hom_comp, CategoryTheory.Functor.mapIso_hom, εIso_hom,
    gen_map_assoc, gen_freeIso]

variable [PreservesFiniteColimits F]

def liftTensor (X Y : ModuleObjects k K C) : L X ⊗ L Y ≅ L (X ⊗ Y) :=
  isoOfUnderlying (comparison F X Y) (compare_comm F X Y)

@[reassoc] theorem q_liftTensor (X Y : ModuleObjects k K C) :
    q (L X) (L Y) ≫ hom (liftTensor F X Y).hom = μ F X.obj Y.obj ≫ F.map (q X Y) :=
  q_compare F X Y

@[reassoc] theorem liftTensor_natural {W X Y Z : ModuleObjects k K C} (f : W ⟶ X) (g : Y ⟶ Z) :
    ((G).map f ⊗ₘ (G).map g) ≫ (liftTensor F X Z).hom =
      (liftTensor F W Y).hom ≫ (G).map (f ⊗ₘ g) := by
  apply hom_ext
  rw [hom_comp, hom_comp, q_tensorHom_assoc, q_liftTensor, q_liftTensor_assoc,
    lift_map, lift_map, lift_map]
  erw [μ_natural_assoc, ← F.map_comp, ← F.map_comp, q_tensorHom]

end CatLib.ModuleObjects.Balanced
