/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:06:57 +08:00
-/
import CatLib.CategoryTheory.Monoidal.SemigroupalRigidity

/-! The ambient target is only monoidal, and no unit axioms are supplied. -/

open CategoryTheory MonoidalCategory CatLib.SemigroupalRigidity
noncomputable section
variable {B H : Type*} [Category* B] [Category* H] [MonoidalCategory B] [MonoidalCategory H]
    (J : B ⥤ H) (u : Nonempty (𝟙_ H ≅ J.obj (𝟙_ B)))
    (μ : ∀ X Y : B, J.obj X ⊗ J.obj Y ≅ J.obj (X ⊗ Y))
    (natural : ∀ {X Y X' Y' : B} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (J.map f ⊗ₘ J.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ J.map (f ⊗ₘ g))
    (assoc : ∀ X Y Z : B,
      (μ X Y).hom ▷ J.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ J.map (α_ X Y Z).hom =
        (α_ (J.obj X) (J.obj Y) (J.obj Z)).hom ≫ J.obj X ◁ (μ Y Z).hom ≫
          (μ X (Y ⊗ Z)).hom)

example (X : B) [HasRightDual X] : HasRightDual (J.obj X) := right J u μ natural assoc X
example (X : B) [HasLeftDual X] : HasLeftDual (J.obj X) := left J u μ natural assoc X

example {X : B} [HasRightDual X] {Y : H} (e : Y ≅ J.obj X) :
    (rightOfIso J u μ natural assoc e).rightDual = J.obj (Xᘁ) := rfl

example {X : B} [HasLeftDual X] {Y : H} (e : Y ≅ J.obj X) :
    (leftOfIso J u μ natural assoc e).leftDual = J.obj (ᘁX) := rfl

example [RigidCategory B] {Y : H} (h : J.essImage Y) : HasRightDual Y × HasLeftDual Y :=
  ⟨rightOfMem J u μ natural assoc h, leftOfMem J u μ natural assoc h⟩

#print axioms pairing
#print axioms right
#print axioms left
#print axioms rightOfIso
#print axioms leftOfIso
#print axioms rightOfMem
#print axioms leftOfMem
