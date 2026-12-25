/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:05:07 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Naturality


/-! # The triangle on free generators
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

variable (X Y : ModuleObjects k K C)

def leftTriple : (X.obj ⊗ 𝟙_ C) ⊗ Y.obj ⟶ (tensor (tensor X (unit k K C)) Y).obj :=
  rightGen X (𝟙_ C) ▷ Y.obj ≫ q (tensor X (unit k K C)) Y

def rightTriple : X.obj ⊗ 𝟙_ C ⊗ Y.obj ⟶ (tensor X (tensor (unit k K C) Y)).obj :=
  X.obj ◁ leftGen (𝟙_ C) Y ≫ q X (tensor (unit k K C) Y)

instance leftTriple_epi : Epi (leftTriple X Y) := by unfold leftTriple; infer_instance

theorem leftTriple_fac :
    leftTriple X Y ≫ hom (map (rightUnit X).hom (𝟙 Y)) =
    (ρ_ X.obj).hom ▷ Y.obj ≫ q X Y := by
  rw [leftTriple, assoc, q_right, ← comp_whiskerRight_assoc, rightGen_unit]

theorem rightTriple_fac :
    rightTriple X Y ≫ hom (map (𝟙 X) (leftUnit Y).hom) =
    X.obj ◁ (λ_ Y.obj).hom ≫ q X Y := by
  rw [rightTriple, assoc, q_left, ← whiskerLeft_comp_assoc, leftGen_unit]

variable [PreservesFiniteColimits (tensorLeft X.obj)]
  [PreservesFiniteColimits (tensorRight Y.obj)]

@[reassoc] theorem triple_assoc :
    leftTriple X Y ≫ hom (associativity X (unit k K C) Y).hom =
      (α_ X.obj (𝟙_ C) Y.obj).hom ≫ rightTriple X Y := by
  have a : leftTriple X Y =
      (X.obj ◁ gen k K (𝟙_ C)) ▷ Y.obj ≫ l X (unit k K C) Y := by
    rw [leftTriple, rightGen, comp_whiskerRight_assoc, l]
  rw [a, assoc, l_assoc, associator_naturality_middle_assoc, rightTriple, leftGen,
    whiskerLeft_comp_assoc, r]

theorem triangle_law :
    (associativity X (unit k K C) Y).hom ≫ map (𝟙 X) (leftUnit Y).hom =
      map (rightUnit X).hom (𝟙 Y) := by
  apply ext
  apply (cancel_epi (leftTriple X Y)).mp
  rw [hom_comp, triple_assoc_assoc, leftTriple_fac, rightTriple_fac, triangle_assoc]

end CatLib.ModuleObjects.Balanced
