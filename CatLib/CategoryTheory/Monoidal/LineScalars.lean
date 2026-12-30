/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:23:09 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ScalarEndomorphisms
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.Unit
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Scalar coordinates of tensor-invertible objects

Endomorphisms of any invertible line have canonical coefficients in
the endomorphisms of the unit. Braiding ensures that tensor products
of endomorphisms multiply the coefficients, independently of which
isomorphism identifies the product line.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace LineScalars
open Preadditive BraidedCategory

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] [Linear k C] [MonoidalLinear k C]
    {X Y Z : C}

local notation "U" => 𝟙_ C

/-- The unit acts on every object by scaling its identity. -/
def scalar (X : C) : (U ⟶ U) →ₗ[k] (X ⟶ X) where
  toFun r := (λ_ X).inv ≫ r ▷ X ≫ (λ_ X).hom
  map_add' := by intros; simp [add_comp, comp_add]
  map_smul' := by intros; simp [Linear.smul_comp, Linear.comp_smul]

@[simp] theorem scalar_id (X : C) : scalar k X (𝟙 _) = 𝟙 _ := by
  simp [scalar]

theorem scalar_comp (X : C) (r s : U ⟶ U) :
    scalar k X (r ≫ s) = scalar k X r ≫ scalar k X s := by
  simp [scalar, comp_whiskerRight]

@[reassoc] theorem naturality (r : U ⟶ U) (f : X ⟶ Y) :
    scalar k X r ≫ f = f ≫ scalar k Y r := by
  simp only [scalar, LinearMap.coe_mk, AddHom.coe_mk, Category.assoc]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]

theorem whiskerRight (r : U ⟶ U) (X Y : C) :
    (scalar k X r) ▷ Y = scalar k (X ⊗ Y) r := by
  simp only [scalar, LinearMap.coe_mk, AddHom.coe_mk, comp_whiskerRight,
    leftUnitor_tensor_hom, leftUnitor_tensor_inv, Category.assoc,
    ← associator_naturality_left_assoc, Iso.hom_inv_id_assoc]

theorem scalar_bijective (h : IsTensorInvertible X) : Function.Bijective (scalar k X) := by
  have := h.isEquivalence_tensorRight
  constructor
  · intro f g e
    apply (tensorRight X).map_injective
    exact (cancel_mono (λ_ X).hom).mp ((cancel_epi (λ_ X).inv).mp e)
  · intro f
    obtain ⟨s,hs⟩ := (tensorRight X).map_surjective ((λ_ X).hom ≫ f ≫ (λ_ X).inv)
    change s ▷ X = _ at hs
    exact ⟨s, by simp [scalar, hs]⟩

/-- Endomorphism coordinates of an invertible line. -/
def coord (h : IsTensorInvertible X) : (X ⟶ X) ≃ₗ[k] (U ⟶ U) :=
  (LinearEquiv.ofBijective (scalar k X) (scalar_bijective k h)).symm

@[simp] theorem scalar_coord (h : IsTensorInvertible X) (f : X ⟶ X) :
    scalar k X (coord k h f) = f :=
  (coord k h).symm_apply_apply f

@[simp] theorem coord_scalar (h : IsTensorInvertible X) (s : U ⟶ U) :
    coord k h (scalar k X s) = s :=
  (coord k h).apply_symm_apply s

@[simp] theorem coord_id (h : IsTensorInvertible X) : coord k h (𝟙 _) = 𝟙 _ := by
  apply (scalar_bijective k h).injective
  simp

theorem coord_comp (h : IsTensorInvertible X) (f g : X ⟶ X) :
    coord k h (f ≫ g) = coord k h f ≫ coord k h g := by
  apply (scalar_bijective k h).injective
  simp [scalar_comp]

variable [BraidedCategory C]

theorem whiskerLeft (r : U ⟶ U) (X Y : C) :
    X ◁ scalar k Y r = scalar k (X ⊗ Y) r := by
  apply (cancel_epi (β_ Y X).hom).mp
  rw [← braiding_naturality_left, whiskerRight, naturality]

theorem tensor (r s : U ⟶ U) (X Y : C) :
    scalar k X r ⊗ₘ scalar k Y s = scalar k (X ⊗ Y) (r ≫ s) := by
  rw [tensorHom_def, whiskerRight, whiskerLeft, scalar_comp]

theorem coord_tensor (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y)
    (hz : IsTensorInvertible Z) (i : X ⊗ Y ≅ Z) (f : X ⟶ X) (g : Y ⟶ Y) :
    coord k hz (i.inv ≫ (f ⊗ₘ g) ≫ i.hom) = coord k hx f ≫ coord k hy g := by
  obtain ⟨r,rfl⟩ := (scalar_bijective k hx).surjective f
  obtain ⟨s,rfl⟩ := (scalar_bijective k hy).surjective g
  rw [tensor, naturality, Iso.inv_hom_id_assoc, coord_scalar, coord_scalar, coord_scalar]

end LineScalars

/-- Scalar endomorphisms of the unit imply scalar endomorphisms of every
invertible object, even over a non-algebraically closed field. -/
theorem IsTensorInvertible.hasScalarEnd {k : Type*} [Field k] {C : Type*}
    [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] {X : C} (hx : IsTensorInvertible X)
    (unit : HasScalarEnd k (𝟙_ C)) : HasScalarEnd k X := by
  apply HasScalarEnd.of_exists_smul
  · intro e
    apply unit.id_ne_zero
    apply (LineScalars.scalar_bijective k hx).injective
    simpa only [LineScalars.scalar_id, map_zero] using e
  · intro f
    obtain ⟨r, rfl⟩ := (LineScalars.scalar_bijective k hx).surjective f
    obtain ⟨a, rfl⟩ := unit.exists_smul r
    exact ⟨a, by simp⟩

end CatLib
