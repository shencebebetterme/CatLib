/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.TensorCat.Centralizer
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
/-! # Lemmas on centralizers in braided monoidal categories -/

universe v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-! ### The relation `Centralize` -/

/-- The unit object centralizes every object. -/
theorem centralize_unit_left (Y : C) : Centralize (𝟙_ C) Y := by
  unfold Centralize
  simp

/-- The double braiding is natural in its first argument. -/
theorem doubleBraiding_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (β_ X' Y).hom ≫ (β_ Y X').hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ f ▷ Y := by
  rw [braiding_naturality_left_assoc, braiding_naturality_right]

/-- If `X₁` centralizes `Y`, the double braiding of `X₁ ⊗ X₂` with `Y` is the double braiding
of `X₂` with `Y`, whiskered by `X₁` and conjugated by the associator. -/
theorem Centralize.doubleBraiding_tensor_left {X₁ X₂ Y : C} (h₁ : Centralize X₁ Y) :
    (β_ (X₁ ⊗ X₂) Y).hom ≫ (β_ Y (X₁ ⊗ X₂)).hom =
      (α_ X₁ X₂ Y).hom ≫ X₁ ◁ ((β_ X₂ Y).hom ≫ (β_ Y X₂).hom) ≫ (α_ X₁ X₂ Y).inv := by
  unfold Centralize at h₁
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, h₁]
  simp

/-- The objects centralizing `Y` are closed under tensor products. -/
theorem Centralize.tensor_left {X₁ X₂ Y : C} (h₁ : Centralize X₁ Y) (h₂ : Centralize X₂ Y) :
    Centralize (X₁ ⊗ X₂) Y := by
  unfold Centralize
  rw [h₁.doubleBraiding_tensor_left, h₂]
  simp

/-- A retract of an object centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_retract {X X' Y : C} (r : Retract X' X) (h : Centralize X Y) :
    Centralize X' Y := by
  unfold Centralize at h ⊢
  have h1 : (β_ X' Y).hom ≫ (β_ Y X').hom =
      (r.i ≫ r.r) ▷ Y ≫ (β_ X' Y).hom ≫ (β_ Y X').hom := by
    rw [r.retract]
    simp
  rw [h1, comp_whiskerRight, Category.assoc, doubleBraiding_naturality_left, reassoc_of% h,
    ← comp_whiskerRight, r.retract, id_whiskerRight]

/-- An object isomorphic to one centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_iso_left {X X' Y : C} (e : X ≅ X') (h : Centralize X Y) :
    Centralize X' Y :=
  h.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- A right dual of an object centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_exactPairing {X X' Y : C} [ExactPairing X X'] (h : Centralize X Y) :
    Centralize X' Y := by
  have key : X ◁ ((β_ X' Y).hom ≫ (β_ Y X').hom) =
      (α_ X X' Y).inv ≫ ((β_ (X ⊗ X') Y).hom ≫ (β_ Y (X ⊗ X')).hom) ≫ (α_ X X' Y).hom := by
    rw [h.doubleBraiding_tensor_left]
    simp
  have hu : (β_ (𝟙_ C) Y).hom ≫ (β_ Y (𝟙_ C)).hom = 𝟙 _ := centralize_unit_left Y
  have hn := doubleBraiding_naturality_left (η_ X X') Y
  have h2 : η_ X X' ▷ Y ≫ (α_ X X' Y).hom ≫ X ◁ ((β_ X' Y).hom ≫ (β_ Y X').hom) =
      η_ X X' ▷ Y ≫ (α_ X X' Y).hom := by
    rw [key, Iso.hom_inv_id_assoc, Category.assoc, reassoc_of% hn, reassoc_of% hu]
  apply (tensorLeftHomEquiv Y X X' (X' ⊗ Y)).injective
  simp only [tensorLeftHomEquiv, Equiv.coe_fn_mk]
  rw [h2]
  simp

/-- A left dual of an object centralizing `Y` centralizes `Y`. -/
theorem Centralize.of_exactPairing_left {X X' Y : C} [ExactPairing X' X] (h : Centralize X Y) :
    Centralize X' Y :=
  letI : ExactPairing X X' := exactPairing_swap X' X
  h.of_exactPairing

/-! ### Centralizers of classes of objects -/

/-- Centralizers are closed under retracts. -/
theorem centralizer_of_retract {P : ObjectProperty C} {X X' : C} (r : Retract X' X)
    (h : centralizer P X) : centralizer P X' :=
  fun Y hY => (h Y hY).of_retract r

/-- Centralizers are closed under isomorphisms. -/
theorem centralizer_of_iso {P : ObjectProperty C} {X X' : C} (e : X ≅ X')
    (h : centralizer P X) : centralizer P X' :=
  fun Y hY => (h Y hY).of_iso_left e

/-! ### The Müger centre -/

end TensorCat
