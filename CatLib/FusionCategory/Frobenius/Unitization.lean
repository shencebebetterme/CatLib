/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:36:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Unitization of an associative multiplication

For Lemma 2.2 of Hexagon 2612.01644v2, adjoin a copy of the tensor unit.
The old summand is the augmentation ideal and the new multiplication
restricts to the original multiplication on it.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Unitization
open CategoryTheory Limits MonoidalCategory MonoidalPreadditive
open scoped MonObj
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {A : C} [HasBinaryBiproduct (𝟙_ C) A]
    (m : A ⊗ A ⟶ A) (hm : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m)

local notation "U" => (𝟙_ C) ⊞ A
local notation "l" => (biprod.inl : 𝟙_ C ⟶ U)
local notation "r" => (biprod.inr : A ⟶ U)

omit [MonoidalPreadditive C] in
private theorem ext_functor (F : C ⥤ C) [F.Additive] {Z : C} {f g : F.obj (U) ⟶ Z}
    (hl : F.map (l) ≫ f = F.map (l) ≫ g) (hr : F.map (r) ≫ f = F.map (r) ≫ g) :
    f = g := by
  have h := congrArg F.map (biprod.total (X := 𝟙_ C) (Y := A))
  rw [F.map_add, F.map_comp, F.map_comp, F.map_id] at h
  rw [← Category.id_comp f, ← Category.id_comp g, ← h, Preadditive.add_comp,
    Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc, hl, hr]

/-- Right multiplication on the old summand. -/
def action : A ⊗ (U) ⟶ A :=
  (A ◁ biprod.fst ≫ (ρ_ A).hom) + (A ◁ biprod.snd ≫ m)

/-- Multiplication on the biproduct with the tensor unit. -/
def mul : (U) ⊗ (U) ⟶ (U) :=
  (biprod.fst ▷ (U) ≫ (λ_ (U)).hom) + (biprod.snd ▷ (U) ≫ action m ≫ biprod.inr)

@[reassoc (attr := simp)] theorem action_inl : A ◁ (l) ≫ action m = (ρ_ A).hom := by
  simp [action, Preadditive.comp_add, ← whiskerLeft_comp_assoc]

@[reassoc (attr := simp)] theorem action_inr : A ◁ (r) ≫ action m = m := by
  simp [action, Preadditive.comp_add, ← whiskerLeft_comp_assoc]

@[reassoc (attr := simp)] theorem inl_mul : (l) ▷ (U) ≫ mul m = (λ_ (U)).hom := by
  simp [mul, Preadditive.comp_add, ← comp_whiskerRight_assoc]

@[reassoc] theorem inr_mul : (r) ▷ (U) ≫ mul m = action m ≫ (r) := by
  simp [mul, Preadditive.comp_add, ← comp_whiskerRight_assoc]

@[reassoc] theorem inl_tensor_mul {X : C} (x : X ⟶ (U)) :
    ((l) ⊗ₘ x) ≫ mul m = (λ_ X).hom ≫ x := by
  rw [tensorHom_def', Category.assoc, inl_mul, leftUnitor_naturality]

@[reassoc] theorem inr_tensor_mul {X : C} (x : X ⟶ (U)) :
    ((r) ⊗ₘ x) ≫ mul m = A ◁ x ≫ action m ≫ (r) := by
  rw [tensorHom_def', Category.assoc, inr_mul]

@[reassoc] theorem inl_inl_mul :
    ((l) ⊗ₘ (l)) ≫ mul m = (λ_ (𝟙_ C)).hom ≫ (l) := inl_tensor_mul m _

@[reassoc] theorem inl_inr_mul :
    ((l) ⊗ₘ (r)) ≫ mul m = (λ_ A).hom ≫ (r) := inl_tensor_mul m _

@[reassoc] theorem inr_inl_mul :
    ((r) ⊗ₘ (l)) ≫ mul m = (ρ_ A).hom ≫ (r) := by
  rw [inr_tensor_mul, action_inl_assoc]

@[reassoc] theorem inr_inr_mul : ((r) ⊗ₘ (r)) ≫ mul m = m ≫ (r) := by
  rw [inr_tensor_mul, action_inr_assoc]

@[reassoc (attr := simp)] theorem mul_inl : (U) ◁ (l) ≫ mul m = (ρ_ (U)).hom := by
  apply ext_functor (A := A) (tensorRight (𝟙_ C))
  · change (l) ▷ _ ≫ _ = (l) ▷ _ ≫ _
    rw [← tensorHom_def_assoc, inl_inl_mul, rightUnitor_naturality, unitors_equal]
  · change (r) ▷ _ ≫ _ = (r) ▷ _ ≫ _
    rw [← tensorHom_def_assoc, inr_inl_mul, rightUnitor_naturality]

@[reassoc] theorem tensor_inl_mul {X : C} (x : X ⟶ (U)) :
    (x ⊗ₘ (l)) ≫ mul m = (ρ_ X).hom ≫ x := by
  rw [tensorHom_def, Category.assoc, mul_inl, rightUnitor_naturality]

omit [MonoidalPreadditive C] in
/-- The scalar summand is the augmentation. -/
@[reassoc] theorem mul_fst :
    mul m ≫ biprod.fst = (biprod.fst ⊗ₘ biprod.fst) ≫ (λ_ (𝟙_ C)).hom := by
  rw [mul, Preadditive.add_comp, Category.assoc, Category.assoc, Category.assoc, biprod.inr_fst,
    comp_zero, comp_zero, add_zero, tensorHom_def, Category.assoc, leftUnitor_naturality]

private theorem tensor_cube_ext {Z : C} {f g : ((U) ⊗ (U)) ⊗ (U) ⟶ Z}
    (h₁ : (((l) ⊗ₘ 𝟙 (U)) ⊗ₘ 𝟙 (U)) ≫ f = (((l) ⊗ₘ 𝟙 (U)) ⊗ₘ 𝟙 (U)) ≫ g)
    (h₂ : (((r) ⊗ₘ (l)) ⊗ₘ 𝟙 (U)) ≫ f = (((r) ⊗ₘ (l)) ⊗ₘ 𝟙 (U)) ≫ g)
    (h₃ : (((r) ⊗ₘ (r)) ⊗ₘ (l)) ≫ f = (((r) ⊗ₘ (r)) ⊗ₘ (l)) ≫ g)
    (h₄ : (((r) ⊗ₘ (r)) ⊗ₘ (r)) ≫ f = (((r) ⊗ₘ (r)) ⊗ₘ (r)) ≫ g) : f = g := by
  apply ext_functor (A := A) (tensorRight (U) ⋙ tensorRight (U))
  · simp only [tensorHom_id] at h₁
    exact h₁
  · apply ext_functor (A := A) (tensorLeft A ⋙ tensorRight (U))
    · simp only [tensorHom_def', comp_whiskerRight, whiskerLeft_id, Category.id_comp,
        Category.assoc] at h₂
      exact h₂
    · apply ext_functor (A := A) (tensorLeft (A ⊗ A))
      · simp only [tensorHom_def', comp_whiskerRight, Category.assoc] at h₃
        exact h₃
      · simp only [tensorHom_def', comp_whiskerRight, Category.assoc] at h₄
        exact h₄

include hm in
theorem mul_assoc : mul m ▷ (U) ≫ mul m = (α_ (U) (U) (U)).hom ≫ (U) ◁ mul m ≫ mul m := by
  apply tensor_cube_ext <;>
    rw [tensorHom_comp_whiskerRight_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc]
  · rw [inl_tensor_mul, inl_tensor_mul, id_tensorHom_id, Category.id_comp]
    monoidal
  · rw [inr_inl_mul, inl_tensor_mul, Category.comp_id, tensorHom_id, comp_whiskerRight,
      Category.assoc, inr_mul, inr_tensor_mul]
    monoidal
  · rw [inr_inr_mul, inr_inl_mul, tensor_inl_mul]
    rw [tensorHom_def', whiskerLeft_comp, Category.assoc, Category.assoc,
      ← tensorHom_def'_assoc, inr_inr_mul]
    monoidal
  · rw [inr_inr_mul, tensorHom_def, comp_whiskerRight, Category.assoc,
      Category.assoc, ← tensorHom_def_assoc, inr_inr_mul, tensorHom_def', whiskerLeft_comp,
      Category.assoc, Category.assoc, ← tensorHom_def'_assoc, inr_inr_mul,
      ← Category.assoc (m ▷ A), hm]
    simp only [Category.assoc]

/-- Adjoining a unit to an associative multiplication. -/
@[instance_reducible] def monObj
    (hm : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m) : MonObj (U) where
  one := biprod.inl
  mul := mul m
  one_mul := inl_mul m
  mul_one := mul_inl m
  mul_assoc := mul_assoc m hm

theorem augmentation (hm : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m) :
    letI := monObj m hm
    IsMonHom (biprod.fst : (U) ⟶ 𝟙_ C) := by
  let := monObj m hm
  exact ⟨biprod.inl_fst, mul_fst m⟩

include hm in
theorem action_assoc :
    A ◁ mul m ≫ action m = (α_ A (U) (U)).inv ≫ action m ▷ (U) ≫ action m := by
  have h := ((r) ▷ (U)) ▷ (U) ≫= mul_assoc m hm
  rw [← Category.assoc, ← comp_whiskerRight, inr_mul, comp_whiskerRight, Category.assoc,
    inr_mul, associator_naturality_left_assoc, ← whisker_exchange_assoc, inr_mul] at h
  apply (cancel_mono (r)).mp
  rw [Category.assoc, Category.assoc, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The action on the augmentation ideal satisfies the right module laws. -/
def rightModule (hm : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m) :
    letI := monObj m hm
    RightModuleObject (U) A :=
  letI := monObj m hm
  ⟨action m, action_inl m, action_assoc m hm⟩

/-- The augmentation ideal as a bundled right module. -/
def ideal (hm : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m) :
    letI := monObj m hm
    RightModules (U) :=
  letI := monObj m hm
  RightModules.ofAction (rightModule m hm)

/-- The inclusion of the augmentation ideal into the regular module. -/
def inclusion (hm : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m) :
    letI := monObj m hm
    ideal m hm ⟶ RightModules.regular (U) :=
  letI := monObj m hm
  { f := (r), h := inr_mul m }

theorem inclusion_epi (hm : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m) [Epi m] :
    letI := monObj m hm
    Epi ((ideal m hm).A ◁ (inclusion m hm).f ≫ (ideal m hm).a) := by
  change Epi (A ◁ (r) ≫ action m)
  rw [action_inr]
  infer_instance

section Braided
open BraidedCategory
variable [BraidedCategory C]

theorem mul_comm (hc : (β_ A A).hom ≫ m = m) :
    (β_ (U) (U)).hom ≫ mul m = mul m := by
  apply ext_functor (A := A) (tensorRight (U))
  · change (l) ▷ _ ≫ _ = (l) ▷ _ ≫ _
    rw [braiding_naturality_left_assoc, mul_inl, braiding_rightUnitor, inl_mul]
  · apply ext_functor (A := A) (tensorLeft A)
    · change A ◁ (l) ≫ (r) ▷ _ ≫ _ = A ◁ (l) ≫ (r) ▷ _ ≫ _
      rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc, braiding_naturality_assoc,
        inl_inr_mul, inr_inl_mul, braiding_leftUnitor_assoc]
    · change A ◁ (r) ≫ (r) ▷ _ ≫ _ = A ◁ (r) ≫ (r) ▷ _ ≫ _
      rw [← tensorHom_def'_assoc, ← tensorHom_def'_assoc, braiding_naturality_assoc,
        inr_inr_mul, ← Category.assoc, hc]

/-- Braided commutativity is preserved by adjoining the tensor unit. -/
theorem commutative (hm : m ▷ A ≫ m = (α_ A A A).hom ≫ A ◁ m ≫ m)
    (hc : (β_ A A).hom ≫ m = m) :
    letI := monObj m hm
    IsCommMonObj (U) := by
  let := monObj m hm
  exact ⟨mul_comm m hc⟩

end Braided
end CatLib.Frobenius.Unitization
