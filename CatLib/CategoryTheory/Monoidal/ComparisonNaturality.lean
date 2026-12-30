/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:11:03 +08:00
-/
module

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:10:12 +08:00
-/

/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:11:20 +08:00
-/

public import Mathlib.CategoryTheory.Monoidal.Multifunctor

/-! # Naturality for tensor comparisons

The comparison is a natural isomorphism of bifunctors. Its two
iterates are natural before imposing associativity or unit axioms.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorComparison
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) (μ : curriedTensorPre F ≅ curriedTensorPost F)

local notation "m" => fun X Y => Iso.app (Iso.app μ X) Y

@[reassoc] theorem natL {X Y : C} (f : X ⟶ Y) (Z : C) :
    F.map f ▷ F.obj Z ≫ (m Y Z).hom = (m X Z).hom ≫ F.map (f ▷ Z) :=
  congrArg (fun a => NatTrans.app a Z) (μ.hom.naturality f)

@[reassoc] theorem natR (X : C) {Y Z : C} (g : Y ⟶ Z) :
    F.obj X ◁ F.map g ≫ (m X Z).hom = (m X Y).hom ≫ F.map (X ◁ g) :=
  (μ.hom.app X).naturality g

theorem natural {X Y Z T : C} (f : X ⟶ Y) (g : Z ⟶ T) :
    (F.map f ⊗ₘ F.map g) ≫ (m Y T).hom = (m X Z).hom ≫ F.map (f ⊗ₘ g) := by
  rw [tensorHom_def,tensorHom_def,F.map_comp,Category.assoc,natR,← Category.assoc,natL,Category.assoc]

@[reassoc] theorem left_natural {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    ((F.map f ⊗ₘ F.map g) ⊗ₘ F.map h) ≫ (m X' Y').hom ▷ F.obj Z' ≫ (m (X' ⊗ Y') Z').hom =
      (m X Y).hom ▷ F.obj Z ≫ (m (X ⊗ Y) Z).hom ≫ F.map ((f ⊗ₘ g) ⊗ₘ h) := by
  rw [← natural,← tensorHom_id,← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,natural,comp_id,id_comp]

@[reassoc] theorem right_natural {X Y Z X' Y' Z' : C} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (F.map f ⊗ₘ (F.map g ⊗ₘ F.map h)) ≫ F.obj X' ◁ (m Y' Z').hom ≫ (m X' (Y' ⊗ Z')).hom =
      F.obj X ◁ (m Y Z).hom ≫ (m X (Y ⊗ Z)).hom ≫ F.map (f ⊗ₘ (g ⊗ₘ h)) := by
  rw [← natural,← id_tensorHom,← id_tensorHom,tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc,natural,comp_id,id_comp]

end CatLib.TensorComparison
