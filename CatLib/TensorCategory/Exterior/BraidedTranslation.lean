/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:56:05 +08:00
-/
module

public import CatLib.TensorCategory.Module.DualCenterAction
public import CatLib.TensorCategory.Module.LeftActionFunctor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The braided action on left modules

To realize FGS (29), take the central object with half-braiding
the inverse of the opposite crossing. Its module lineator uses the
original positive crossing from the algebra to the tensor factor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] {M N : LeftActionModules C B} {X Y Z : C}

/-- The lift of tensoring on the left. -/
def translate (B : C) [MonObj B] (X : C) :
    LeftActionModules C B ⥤ LeftActionModules C B :=
  letI := reverseBraiding C
  (map B).obj (ModuleFunctor.centralTranslation ((Center.ofBraided C).obj X))

theorem translate_obj (X : C) (M : LeftActionModules C B) :
    ((translate B X).obj M).A = X ⊗ M.A := rfl

/-- The crossing is exactly `c_{B,X}` in (29). -/
theorem translate_action (X : C) (M : LeftActionModules C B) :
    ((translate B X).obj M).a =
      (((α_ B X M.A).inv ≫ (β_ B X).hom ▷ M.A) ≫ (α_ X B M.A).hom) ≫ X ◁ M.a := rfl

theorem translate_map (X : C) (g : M ⟶ N) : ((translate B X).map g).f = X ◁ g.f := rfl

/-- Tensoring a morphism with the identity is a module map. -/
def translateLeft (f : X ⟶ Y) (M : LeftActionModules C B) :
    (translate B X).obj M ⟶ (translate B Y).obj M where
  f := f ▷ M.A
  h := by
    rw [translate_action, translate_action]
    change B ◁ f ▷ M.A ≫ _ = _
    simp only [assoc]
    rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      whisker_exchange]

/-- The ordinary associator gives the module associator. -/
def translateAssoc (X Y : C) (M : LeftActionModules C B) :
    (translate B (X ⊗ Y)).obj M ≅ (translate B X).obj ((translate B Y).obj M) :=
  Monad.Algebra.isoMk (α_ X Y M.A) (by
    rw [translate_action, translate_action, translate_action]
    change B ◁ (α_ X Y M.A).hom ≫
      (((α_ B X (Y ⊗ M.A)).inv ≫ (β_ B X).hom ▷ (Y ⊗ M.A)) ≫ (α_ X B (Y ⊗ M.A)).hom) ≫
        X ◁ ((((α_ B Y M.A).inv ≫ (β_ B Y).hom ▷ M.A) ≫ (α_ Y B M.A).hom) ≫
          Y ◁ M.a) = _ ≫ (α_ X Y M.A).hom
    simp only [braiding_tensor_right_hom, comp_whiskerRight, whiskerLeft_comp, assoc]
    monoidal)

/-- The ordinary unitor gives the module unitor. -/
def translateUnit (M : LeftActionModules C B) : (translate B (𝟙_ C)).obj M ≅ M :=
  Monad.Algebra.isoMk (λ_ M.A) (by
    rw [translate_action]
    change B ◁ (λ_ M.A).hom ≫ M.a = _ ≫ (λ_ M.A).hom
    rw [braiding_tensorUnit_right]
    monoidal)

end LeftActionModules.Braided

end CatLib
