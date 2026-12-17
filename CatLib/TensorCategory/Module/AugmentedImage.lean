/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:19:32 +08:00
-/
module

public import CatLib.CategoryTheory.Monad.ExtendAlongFree
public import CatLib.TensorCategory.Module.InternalRightModules

/-! # Extension of an augmented tensor functor to right modules

A character of the image of an algebra A makes F into a right module for the
monad (− ⊗ A). Its coequalizer extension sends free A-modules back to F.
-/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory MonoidalCategory MonObj Limits
open Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal] (A : Mon C) (χ : F.mapMon.obj A ⟶ Mon.trivial D)

private theorem character_one :
    F.map η[A.X] ≫ χ.hom = Functor.OplaxMonoidal.η F := by
  apply (cancel_epi (Functor.LaxMonoidal.ε F)).mp
  rw [Functor.Monoidal.ε_η]
  exact (Category.assoc ..).symm.trans (IsMonHom.one_hom χ.hom)

private theorem character_mul :
    F.map μ[A.X] ≫ χ.hom = δ F A.X A.X ≫ (χ.hom ⊗ₘ χ.hom) ≫ (λ_ (𝟙_ D)).hom := by
  apply (cancel_epi (Functor.LaxMonoidal.μ F A.X A.X)).mp
  rw [Functor.Monoidal.μ_δ_assoc]
  exact (Category.assoc ..).symm.trans (IsMonHom.mul_hom χ.hom)

/-- Tensoring with the image character, followed by the right unitor. -/
def augmentedAction (X : C) : F.obj (X ⊗ A.X) ⟶ F.obj X :=
  δ F X A.X ≫ F.obj X ◁ χ.hom ≫ (ρ_ (F.obj X)).hom

private theorem character_tensor {Q : D} (f : Q ⟶ 𝟙_ D) (Y : D) :
    (α_ Y Q Q).hom ≫ Y ◁ ((f ⊗ₘ f) ≫ (λ_ (𝟙_ D)).hom) ≫ (ρ_ Y).hom =
      (Y ⊗ Q) ◁ f ≫ (ρ_ (Y ⊗ Q)).hom ≫ Y ◁ f ≫ (ρ_ Y).hom := by
  simp only [tensorHom_def', whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← associator_naturality_middle_assoc,
    ← rightUnitor_naturality_assoc (Y ◁ f)]
  monoidal

include χ in
/-- The character gives an action of the right-module monad on F. -/
def augmentedMonadAction : FunctorMonadAction (rightModuleMonad A.X) F where
  act := {
    app := augmentedAction F A χ
    naturality := fun {X Y} f => by
      change F.map (f ▷ A.X) ≫ augmentedAction F A χ Y = augmentedAction F A χ X ≫ F.map f
      rw [augmentedAction, augmentedAction, ← δ_natural_left_assoc, ← whisker_exchange_assoc,
        Category.assoc, Category.assoc]
      exact congrArg (fun t => δ F X A.X ≫ F.obj X ◁ χ.hom ≫ t) (rightUnitor_naturality (F.map f)) }
  unit X := by
    change F.map ((ρ_ X).inv ≫ X ◁ η[A.X]) ≫ augmentedAction F A χ X = 𝟙 _
    rw [augmentedAction, F.map_comp, Category.assoc, ← δ_natural_right_assoc,
      ← whiskerLeft_comp_assoc, character_one, ← right_unitality_assoc, Iso.inv_hom_id]
  assoc X := by
    change F.map ((α_ X A.X A.X).hom ≫ X ◁ μ[A.X]) ≫ augmentedAction F A χ X =
      augmentedAction F A χ (X ⊗ A.X) ≫ augmentedAction F A χ X
    rw [augmentedAction, augmentedAction, F.map_comp, Category.assoc, ← δ_natural_right_assoc,
      ← whiskerLeft_comp_assoc, character_mul, whiskerLeft_comp, Category.assoc,
      ← Functor.OplaxMonoidal.associativity_assoc]
    erw [character_tensor (Q := F.obj A.X) χ.hom (F.obj X)]
    simp only [Category.assoc]
    erw [← whisker_exchange_assoc (δ F X A.X) χ.hom, rightUnitor_naturality_assoc (δ F X A.X)]

/-- Extension to internal right modules by evaluating the image algebra at χ. -/
def augmentedExtension [HasCoequalizers D] : RightModules A.X ⥤ D :=
  (augmentedMonadAction F A χ).extension

/-- Extension of the functor along the free A-module functor. -/
def augmentedFreeIso [HasCoequalizers D] :
    (rightModuleMonad A.X).free ⋙ augmentedExtension F A χ ≅ F :=
  (augmentedMonadAction F A χ).factorIso

end CatLib.RightModules

