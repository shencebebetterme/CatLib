/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:08:54 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Actions
public import CatLib.TensorCategory.Module.DeligneLineator
public import CatLib.TensorCategory.Module.BimoduleFunctors

/-! # Left multiplication commuting with two right actions

Let L and R be commuting tensor functors into E. They act on E by
right multiplication. Left multiplication by any object of E commutes
with both actions and with their interchange.
-/

@[expose] public section
noncomputable section
namespace CatLib.CommutingTranslations
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open Functor.OplaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    {L : Cᴹᵒᵖ ⥤ E} {R : D ⥤ E} [L.Monoidal] [R.Monoidal]
    (t : CommutingTranslations L R)

local notation "J" => MonoidalRightAction.curriedAction E E

theorem move (X m A B Y : E) (f : Y ⟶ A ⊗ B) :
    (α_ X m Y).hom ≫ X ◁ (m ◁ f ≫ (α_ m A B).inv) =
      ((X ⊗ m) ◁ f ≫ (α_ (X ⊗ m) A B).inv) ≫ (α_ X m A).hom ▷ B ≫
        (α_ X (m ⊗ A) B).hom := by
  rw [whiskerLeft_comp, ← associator_naturality_right_assoc, Category.assoc]
  monoidal

variable (L) in
/-- Left multiplication as a left module functor for the restricted action. -/
def multiplyLeft (X : E) :
    letI := leftAction (L ⋙ (J))
    ModuleFunctor C E E := by
  letI := leftAction (L ⋙ (J))
  refine ModuleFunctor.ofLineator (F := tensorLeft X)
    (fun A m => α_ X m (L.obj (mop A))) ?_ ?_ ?_
  · intro A B f m
    exact associator_naturality_right X m (L.map f.mop)
  · intro A m n f
    exact associator_naturality_middle X f (L.obj (mop A))
  · intro A B m
    exact move X m _ _ _ (δ L (mop B) (mop A))

variable (R) in
/-- Left multiplication as a right module functor for the other action. -/
def multiplyRight (X : E) :
    letI := rightAction (R ⋙ (J))
    ModuleFunctor Dᴹᵒᵖ E E := by
  letI := rightAction (R ⋙ (J))
  refine ModuleFunctor.ofLineator (F := tensorLeft X)
    (fun A m => α_ X m (R.obj A.unmop)) ?_ ?_ ?_
  · intro A B f m
    exact associator_naturality_right X m (R.map f.unmop)
  · intro A m n f
    exact associator_naturality_middle X f (R.obj A.unmop)
  · intro A B m
    exact move X m _ _ _ (δ R B.unmop A.unmop)

theorem cross (X m A B : E) (f : B ⊗ A ⟶ A ⊗ B) :
    ((α_ (X ⊗ m) B A).hom ≫ (X ⊗ m) ◁ f ≫ (α_ (X ⊗ m) A B).inv) ≫
      (α_ X m A).hom ▷ B ≫ (α_ X (m ⊗ A) B).hom =
    (α_ X m B).hom ▷ A ≫ (α_ X (m ⊗ B) A).hom ≫
      X ◁ ((α_ m B A).hom ≫ m ◁ f ≫ (α_ m A B).inv) := by
  simp only [Category.assoc, whiskerLeft_comp]
  rw [pentagon_assoc, ← associator_naturality_right_assoc]
  monoidal

/-- Left multiplication preserves the interchange of the two actions. -/
def multiply (X : E) :
    letI := leftAction (L ⋙ (J))
    letI := rightAction (R ⋙ (J))
    letI := (t.map (J)).bimodule
    BimoduleFunctor C D E E := by
  letI := leftAction (L ⋙ (J))
  letI := rightAction (R ⋙ (J))
  letI := (t.map (J)).bimodule
  exact {
    toModuleFunctor := multiplyLeft L X
    rightLinear := (multiplyRight R X).linear
    interchange A m B := cross X m _ _ (t.swap (mop A) B).hom }

end CatLib.CommutingTranslations
