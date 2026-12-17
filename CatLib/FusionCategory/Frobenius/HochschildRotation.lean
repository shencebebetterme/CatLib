/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:32:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HochschildComparison

/-! # Rotation laws for the trace of bimodules

The cyclic face only uses invariants. Keeping its laws separate from
duality lets the same proof work on finite objects and ind-objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

/-- Linear rotation on invariants with the pivotal block identities. -/
structure Rotation (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] where
  rot (X Y : C) : (𝟙_ C ⟶ X ⊗ Y) →ₗ[k] (𝟙_ C ⟶ Y ⊗ X)
  first {X X' Y : C} (g : X ⟶ X') (f : 𝟙_ C ⟶ X ⊗ Y) :
    rot X' Y (f ≫ g ▷ Y) = rot X Y f ≫ Y ◁ g
  rest {X Y Y' : C} (g : Y ⟶ Y') (f : 𝟙_ C ⟶ X ⊗ Y) :
    rot X Y' (f ≫ X ◁ g) = rot X Y f ≫ g ▷ X
  twice {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) : rot Y X (rot X Y f) = f
  tensor (X Y Z : C) (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ Z)) :
    rot Y (Z ⊗ X) (rot X (Y ⊗ Z) f ≫ (α_ Y Z X).hom) ≫ (α_ Z X Y).hom =
      rot (X ⊗ Y) Z (f ≫ (α_ X Y Z).inv)
  onPair {X Y : C} (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y) :
    rot X Y (pair a b) = pair b a

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]

/-- Rotation of invariants from a pivotal structure. -/
def pivotalRotation (k : Type*) [Field k] [Linear k C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RightRigidCategory C] (p : PivotalStructure C) : Rotation k C where
  rot X Y := ⟨⟨rotateForm p X Y, rotate_add p⟩, rotate_smul p k⟩
  first := rotateForm_natural_first p
  rest := rotateForm_natural_rest p
  twice := rotate_twice p
  tensor := rotateForm_tensor p
  onPair := rotate_pair p

namespace Rotation
variable (B : C) {k : Type*} [Field k] [Linear k C] (p : Rotation k C) {M N : C}

/-- Rotate the final slot to the front and apply the left action. -/
def cyclic (l : B ⊗ M ⟶ M) : (𝟙_ C ⟶ M ⊗ B) →ₗ[k] (𝟙_ C ⟶ M) :=
  (Linear.rightComp k (𝟙_ C) l).comp (p.rot M B)

theorem cyclic_apply (l : B ⊗ M ⟶ M) (f : 𝟙_ C ⟶ M ⊗ B) :
    cyclic B p l f = p.rot M B f ≫ l := rfl

theorem cyclic_map {l : B ⊗ M ⟶ M} {l' : B ⊗ N ⟶ N} {u : M ⟶ N}
    (h : l ≫ u = B ◁ u ≫ l') (f : 𝟙_ C ⟶ M ⊗ B) :
    cyclic B p l f ≫ u = cyclic B p l' (f ≫ u ▷ B) := by
  rw [cyclic_apply, cyclic_apply, p.first, Category.assoc, h, Category.assoc]

variable [MonObj B]

theorem cyclic_cyclic {l : B ⊗ M ⟶ M} (h : μ[B] ▷ M ≫ l = (α_ _ _ _).hom ≫ B ◁ l ≫ l)
    (f : 𝟙_ C ⟶ (M ⊗ B) ⊗ B) :
    cyclic B p l (cyclic B p (extend B l) f) = cyclic B p l (f ≫ right B M) := by
  have hr := p.tensor B M B (p.rot (M ⊗ B) B f)
  rw [p.twice] at hr
  simp only [cyclic_apply, extend, right]
  rw [← Category.assoc, p.first, ← hr, ← Category.assoc f, p.rest]
  simp only [Category.assoc, h]

end Rotation
end CatLib.Frobenius.Hochschild
