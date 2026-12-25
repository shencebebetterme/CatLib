/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:03:31 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.FreeRight
public import CatLib.CategoryTheory.Linear.ModuleObjects.Change


/-! # The regular copower of the tensor unit is a two-sided unit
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

variable (M : ModuleObjects k K C)

variable (k K C) in
abbrev unit : ModuleObjects k K C := free (𝟙_ C)

def leftUnit : tensor (unit k K C) M ≅ M :=
  (isoOfUnderlying (M := M) (N := tensor (unit k K C) M)
    ((λ_ M.obj).symm ≪≫ freeLeft _ M) (fun a => by
      change _ ≫ (λ_ M.obj).inv ≫ leftGen _ M = ((λ_ M.obj).inv ≫ leftGen _ M) ≫ _
      rw [assoc, leftGen_action, leftUnitor_inv_naturality_assoc])).symm

def rightUnit : tensor M (unit k K C) ≅ M :=
  (isoOfUnderlying (M := M) (N := tensor M (unit k K C))
    ((ρ_ M.obj).symm ≪≫ freeRight M _) (fun a => by
      change _ ≫ (ρ_ M.obj).inv ≫ rightGen M _ = ((ρ_ M.obj).inv ≫ rightGen M _) ≫ _
      rw [assoc, rightGen_action, rightUnitor_inv_naturality_assoc])).symm

@[reassoc] theorem leftGen_unit :
    leftGen (𝟙_ C) M ≫ hom (leftUnit M).hom = (λ_ M.obj).hom :=
  (freeLeft (𝟙_ C) M).hom_inv_id_assoc _

@[reassoc] theorem rightGen_unit :
    rightGen M (𝟙_ C) ≫ hom (rightUnit M).hom = (ρ_ M.obj).hom :=
  (freeRight M (𝟙_ C)).hom_inv_id_assoc _

@[reassoc] theorem leftUnit_inv :
    hom (leftUnit M).inv = (λ_ M.obj).inv ≫ leftGen (𝟙_ C) M := rfl

@[reassoc] theorem rightUnit_inv :
    hom (rightUnit M).inv = (ρ_ M.obj).inv ≫ rightGen M (𝟙_ C) := rfl

instance leftGen_iso (X : C) : IsIso (leftGen X M) := (freeLeft X M).isIso_hom
instance rightGen_iso (X : C) : IsIso (rightGen M X) := (freeRight M X).isIso_hom

@[reassoc] theorem leftUnit_fac :
    gen k K (𝟙_ C) ▷ M.obj ≫ q (unit k K C) M ≫ hom (leftUnit M).hom = (λ_ M.obj).hom :=
  (assoc _ _ _).symm.trans (leftGen_unit M)

@[reassoc] theorem rightUnit_fac :
    M.obj ◁ gen k K (𝟙_ C) ≫ q M (unit k K C) ≫ hom (rightUnit M).hom = (ρ_ M.obj).hom :=
  (assoc _ _ _).symm.trans (rightGen_unit M)

end CatLib.ModuleObjects.Balanced
