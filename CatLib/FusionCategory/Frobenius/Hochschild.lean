/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:55:22 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherCyclicRotation
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.Abel

/-!
# Low-degree Hochschild chains of invariant morphisms

In §3 of Hexagon 2612.01644v2 the cyclic face moves the last factor to the front
by pivotal duality. We construct the first two boundaries for a monoid object
in the original category, and verify their composite is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C)

/-- Rotating two complementary blocks successively fixes an invariant morphism. -/
theorem rotate_twice {X Y : C} (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p Y X (rotateForm p X Y f) = f := by
  have h := rotateForm_tensor p X Y (𝟙_ C) (f ≫ X ◁ (ρ_ Y).inv)
  have hu : p.iso.app (𝟙_ C) = FusionCenter.doubleDualUnit := Iso.ext (pivotal_unit_component p)
  have he : (f ≫ X ◁ (ρ_ Y).inv) ≫ (α_ X Y (𝟙_ C)).inv = f ≫ (ρ_ _).inv := by
    monoidal
  rw [he, rotateForm_to_unit p hu, rotateForm_natural_rest, Category.assoc,
    triangle_assoc_comp_right_inv, rotateForm_natural_rest, Category.assoc] at h
  apply (cancel_mono (λ_ (X ⊗ Y)).inv).mp
  convert h using 1
  monoidal

variable (B : C) [MonObj B]

/-- Multiply the first two slots. -/
def first (f : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) := f ≫ μ[B] ▷ B

/-- Multiply the last two slots. -/
def middle (f : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) := (f ≫ (α_ B B B).hom) ≫ B ◁ μ[B]

/-- Rotate the first block to the end, then multiply the new first two slots. -/
def last (f : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) :=
  (rotateForm p (B ⊗ B) B f ≫ (α_ B B B).inv) ≫ μ[B] ▷ B

omit [RightRigidCategory C] in
theorem first_middle (f : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) :
    first B f ≫ μ[B] = middle B f ≫ μ[B] := by
  simp only [first, middle, Category.assoc, MonObj.mul_assoc]

theorem first_last (f : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) :
    rotateForm p B B (first B f) ≫ μ[B] = last p B f ≫ μ[B] := by
  rw [first, last, rotateForm_natural_first, Category.assoc, Category.assoc, Category.assoc,
    MonObj.mul_assoc, Iso.inv_hom_id_assoc]

theorem middle_last (f : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) :
    rotateForm p B B (middle B f) ≫ μ[B] = rotateForm p B B (last p B f) ≫ μ[B] := by
  have h := rotateForm_tensor p B B B (rotateForm p (B ⊗ B) B f)
  rw [rotate_twice] at h
  rw [middle, last, rotateForm_natural_rest, rotateForm_natural_first, ← h]
  simp only [Category.assoc, MonObj.mul_assoc]

variable [Preadditive C] [MonoidalPreadditive C]

/-- Boundary from degree one to degree zero. -/
def b₁ (f : 𝟙_ C ⟶ B ⊗ B) : 𝟙_ C ⟶ B :=
  f ≫ μ[B] - rotateForm p B B f ≫ μ[B]

/-- Boundary from degree two to degree one. -/
def b₂ (f : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) : 𝟙_ C ⟶ B ⊗ B :=
  first B f - middle B f + last p B f

theorem rotate_add {X Y : C} (f g : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p X Y (f + g) = rotateForm p X Y f + rotateForm p X Y g := by
  simp [rotateForm, rotateFormWith, monoidalComp, Preadditive.add_comp, Preadditive.comp_add]

theorem rotate_sub {X Y : C} (f g : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p X Y (f - g) = rotateForm p X Y f - rotateForm p X Y g := by
  rw [eq_sub_iff_add_eq, ← rotate_add, sub_add_cancel]

/-- The first composite of Hochschild boundaries vanishes on all invariant tensors. -/
theorem b₁_b₂ (f : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) : b₁ p B (b₂ p B f) = 0 := by
  simp only [b₁, b₂, rotate_add, rotate_sub, Preadditive.add_comp, Preadditive.sub_comp,
    first_middle, first_last, middle_last]
  abel

variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

theorem rotate_smul {X Y : C} (r : k) (f : 𝟙_ C ⟶ X ⊗ Y) :
    rotateForm p X Y (r • f) = r • rotateForm p X Y f := by
  simp [rotateForm, rotateFormWith, monoidalComp, Linear.smul_comp, Linear.comp_smul]

/-- The degree-one boundary as a linear map. -/
def boundaryOne : (𝟙_ C ⟶ B ⊗ B) →ₗ[k] (𝟙_ C ⟶ B) where
  toFun := b₁ p B
  map_add' f g := by
    simp only [b₁, rotate_add, Preadditive.add_comp]
    abel
  map_smul' r f := by
    simp only [b₁, rotate_smul, Linear.smul_comp, RingHom.id_apply, smul_sub]

/-- The degree-two boundary as a linear map. -/
def boundaryTwo : (𝟙_ C ⟶ (B ⊗ B) ⊗ B) →ₗ[k] (𝟙_ C ⟶ B ⊗ B) where
  toFun := b₂ p B
  map_add' f g := by
    simp only [b₂, first, middle, last, rotate_add, Preadditive.add_comp]
    abel
  map_smul' r f := by
    simp only [b₂, first, middle, last, rotate_smul, Linear.smul_comp, RingHom.id_apply,
      smul_sub, smul_add]

theorem boundaryOne_comp_boundaryTwo :
    (boundaryOne p B k).comp (boundaryTwo p B k) = 0 :=
  LinearMap.ext (b₁_b₂ p B)

end CatLib.Frobenius.Hochschild
