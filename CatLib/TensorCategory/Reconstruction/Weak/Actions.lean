/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:08:47 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.SeparableFrobenius
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # The actions of the unit fiber

For a separable Frobenius functor the lax structure gives each F(X) a
left and a right action of F(𝟙), and the oplax structure gives coactions.
These identities express the interaction with the tensorator and its
section. They are used to compute the weak counital maps in EGNO 7.23.11.
-/

@[expose] public section
namespace CatLib.FiberEnd.Weak

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.LaxMonoidal] [F.OplaxMonoidal]
  (u : 𝟙_ D ⟶ F.obj (𝟙_ C)) (v : F.obj (𝟙_ C) ⟶ 𝟙_ D)

/-- Left multiplication by an element of the unit fiber. -/
def leftAction (X : C) : F.obj X ⟶ F.obj X :=
  (λ_ (F.obj X)).inv ≫ u ▷ F.obj X ≫ μ F (𝟙_ C) X ≫ F.map (λ_ X).hom

/-- Right multiplication by an element of the unit fiber. -/
def rightAction (X : C) : F.obj X ⟶ F.obj X :=
  (ρ_ (F.obj X)).inv ≫ F.obj X ◁ u ≫ μ F X (𝟙_ C) ≫ F.map (ρ_ X).hom

/-- Right coaction followed by a functional on the unit fiber. -/
def rightCoaction (X : C) : F.obj X ⟶ F.obj X :=
  F.map (ρ_ X).inv ≫ δ F X (𝟙_ C) ≫ F.obj X ◁ v ≫ (ρ_ (F.obj X)).hom

omit [F.OplaxMonoidal] in
@[reassoc] theorem leftAction_natural {X Y : C} (f : X ⟶ Y) :
    F.map f ≫ leftAction F u Y = leftAction F u X ≫ F.map f := by
  simp only [leftAction, Category.assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, μ_natural_right_assoc, ← F.map_comp, leftUnitor_naturality]

omit [F.LaxMonoidal] in
@[reassoc] theorem rightCoaction_natural {X Y : C} (f : X ⟶ Y) :
    rightCoaction F v X ≫ F.map f = F.map f ≫ rightCoaction F v Y := by
  simp only [rightCoaction, Category.assoc, ← rightUnitor_naturality,
    whisker_exchange_assoc, δ_natural_left_assoc, ← F.map_comp_assoc, rightUnitor_inv_naturality]

omit [F.OplaxMonoidal] in
@[reassoc] theorem leftAction_unit : ε F ≫ leftAction F u (𝟙_ C) = u := by
  rw [leftAction, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, unitors_equal,
    ← Functor.LaxMonoidal.right_unitality, rightUnitor_naturality, ← unitors_equal,
    Iso.inv_hom_id_assoc]

omit [F.LaxMonoidal] in
@[reassoc] theorem rightCoaction_counit : rightCoaction F v (𝟙_ C) ≫ η F = v := by
  simp only [rightCoaction, Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← unitors_inv_equal,
    ← Functor.OplaxMonoidal.left_unitality_assoc, ← unitors_equal,
    leftUnitor_naturality, Iso.inv_hom_id_assoc]

omit [F.OplaxMonoidal] in
/-- Tensoring over the unit fiber balances its two actions. -/
@[reassoc] theorem balance (X Y : C) :
    F.obj X ◁ leftAction F u Y ≫ μ F X Y = rightAction F u X ▷ F.obj Y ≫ μ F X Y := by
  simp only [leftAction, rightAction, comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    μ_natural_left, μ_natural_right]
  rw [← triangle, F.map_comp, Functor.LaxMonoidal.associativity_assoc,
    associator_naturality_middle_assoc, triangle_assoc_comp_right_inv_assoc]

variable [IsSeparableFrobenius F]

/-- The split inclusion respects the left action on its first factor. -/
@[reassoc] theorem split_leftAction (X Y : C) :
    δ F X Y ≫ leftAction F u X ▷ F.obj Y = leftAction F u (X ⊗ Y) ≫ δ F X Y := by
  simp only [leftAction, comp_whiskerRight, Category.assoc, leftUnitor_inv_whiskerRight_assoc]
  rw [leftUnitor_inv_naturality_assoc, ← associator_inv_naturality_left_assoc,
    whisker_exchange_assoc, IsSeparableFrobenius.frobenius_inv_assoc,
    δ_natural_left, ← F.map_comp_assoc, ← leftUnitor_tensor_hom]

/-- The tensorator respects the right coaction on its last factor. -/
@[reassoc] theorem rightCoaction_merge (X Y : C) :
    F.obj X ◁ rightCoaction F v Y ≫ μ F X Y = μ F X Y ≫ rightCoaction F v (X ⊗ Y) := by
  simp only [rightCoaction, whiskerLeft_comp, Category.assoc, whiskerLeft_rightUnitor_assoc]
  rw [associator_inv_naturality_right_assoc, ← rightUnitor_naturality, whisker_exchange_assoc,
    IsSeparableFrobenius.frobenius_inv_assoc, μ_natural_right_assoc, ← F.map_comp_assoc,
    ← rightUnitor_tensor_inv]

end CatLib.FiberEnd.Weak
