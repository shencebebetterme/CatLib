/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Monoidal.Centralizer.Muger
public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
/-! # Lemmas on centralizers in braided monoidal categories -/

universe v u

namespace CatLib

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-! ### The relation `Centralizes` -/

/-- Unfolding of `Centralizes`: the double braiding is the identity. -/
theorem centralize_iff {X Y : C} :
    Centralizes X Y ↔ (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  Iff.rfl

/-- If `X` and `Y` centralize each other, the braiding `c_{Y,X}` is the inverse of `c_{X,Y}`. -/
theorem Centralizes.braiding_hom_eq_inv {X Y : C} (h : Centralizes X Y) :
    (β_ Y X).hom = (β_ X Y).inv :=
  (centralizes_iff_braiding _ _).mp h.symm

/-- The unit object is centralized by every object. -/
theorem Centralizes.unit_right (X : C) : Centralizes X (𝟙_ C) :=
  (Centralizes.unit_left X).symm

/-- The double braiding is natural in its first argument. -/
theorem braiding_comp_naturality_left {X X' : C} (f : X ⟶ X') (Y : C) :
    f ▷ Y ≫ (β_ X' Y).hom ≫ (β_ Y X').hom = (β_ X Y).hom ≫ (β_ Y X).hom ≫ f ▷ Y := by
  simpa only [doubleBraiding, Iso.trans_hom, Category.assoc] using
    doubleBraiding_naturality_left f Y

/-- The double braiding with a tensor product, by the hexagon identities. -/
theorem doubleBraiding_tensor_right_hom (V X Y : C) :
    (α_ V X Y).hom ≫ (doubleBraiding V (X ⊗ Y)).hom ≫ (α_ V X Y).inv =
      (β_ V X).hom ▷ Y ≫ ((α_ X V Y).hom ≫ X ◁ (doubleBraiding V Y).hom ≫ (α_ X V Y).inv) ≫
        (β_ X V).hom ▷ Y := by
  simp [doubleBraiding]

/-- The double braiding of a tensor product `Y ⊗ Z` with `X`, by the hexagon identities. -/
theorem doubleBraiding_tensor_left_hom (Y Z X : C) :
    (α_ Y Z X).inv ≫ (doubleBraiding (Y ⊗ Z) X).hom ≫ (α_ Y Z X).hom =
      Y ◁ (β_ Z X).hom ≫ ((α_ Y X Z).inv ≫ (doubleBraiding Y X).hom ▷ Z ≫ (α_ Y X Z).hom) ≫
        Y ◁ (β_ X Z).hom := by
  simp [doubleBraiding]

/-- Conjugating the double braiding on `V ⊗ X` by the braiding gives the double braiding on
`X ⊗ V`. -/
theorem braiding_comp_doubleBraiding (V X : C) :
    (β_ V X).hom ≫ (doubleBraiding X V).hom = (doubleBraiding V X).hom ≫ (β_ V X).hom := by
  simp [doubleBraiding]

/-- A transparent first factor drops out of the double braiding. -/
theorem Centralizes.doubleBraiding_tensor_left {X₁ X₂ Y : C} (h : Centralizes X₁ Y) :
    (doubleBraiding (X₁ ⊗ X₂) Y).hom =
      (α_ X₁ X₂ Y).hom ≫ X₁ ◁ (doubleBraiding X₂ Y).hom ≫ (α_ X₁ X₂ Y).inv := by
  apply (cancel_epi (α_ X₁ X₂ Y).inv).mp
  apply (cancel_mono (α_ X₁ X₂ Y).hom).mp
  rw [Category.assoc, doubleBraiding_tensor_left_hom]
  rw [show (doubleBraiding X₁ Y).hom = 𝟙 _ from h]
  simp [doubleBraiding]

/-- Centralizing is a symmetric relation, as an equivalence. -/
theorem centralize_comm {X Y : C} : Centralizes X Y ↔ Centralizes Y X :=
  ⟨Centralizes.symm, Centralizes.symm⟩

/-- The objects centralized by `X` are closed under tensor products. -/
theorem Centralizes.tensor_right {X Y₁ Y₂ : C} (h₁ : Centralizes X Y₁) (h₂ : Centralizes X Y₂) :
    Centralizes X (Y₁ ⊗ Y₂) :=
  (h₁.symm.tensor_left h₂.symm).symm

/-- A retract of an object centralizing `Y` centralizes `Y`. -/
theorem Centralizes.of_retract {X X' Y : C} (r : Retract X' X) (h : Centralizes X Y) :
    Centralizes X' Y := by
  simp only [Centralizes, doubleBraiding, Iso.trans_hom] at h ⊢
  have h1 : (β_ X' Y).hom ≫ (β_ Y X').hom =
      (r.i ≫ r.r) ▷ Y ≫ (β_ X' Y).hom ≫ (β_ Y X').hom := by
    rw [r.retract]
    simp
  rw [h1, comp_whiskerRight, Category.assoc, braiding_comp_naturality_left, reassoc_of% h,
    ← comp_whiskerRight, r.retract, id_whiskerRight]

/-- An object isomorphic to one centralizing `Y` centralizes `Y`. -/
theorem Centralizes.of_iso_left {X X' Y : C} (e : X ≅ X') (h : Centralizes X Y) :
    Centralizes X' Y :=
  h.of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩

/-- An object isomorphic to one centralized by `X` is centralized by `X`. -/
theorem Centralizes.of_iso_right {X Y Y' : C} (e : Y ≅ Y') (h : Centralizes X Y) :
    Centralizes X Y' :=
  (h.symm.of_iso_left e).symm

/-- A left dual of an object centralizing `Y` centralizes `Y`. -/
theorem Centralizes.of_exactPairing_left {X X' Y : C} [ExactPairing X' X] (h : Centralizes X Y) :
    Centralizes X' Y :=
  letI : ExactPairing X X' := exactPairing_swap X' X
  h.dual_left

/-- The point of a biproduct of finitely many objects centralizing `Y` centralizes `Y`. -/
theorem Centralizes.of_isBilimit [Preadditive C] [MonoidalPreadditive C] {J : Type*} [Fintype J]
    {f : J → C} {b : Bicone f} (hb : b.IsBilimit) {Y : C} (h : ∀ j, Centralizes (f j) Y) :
    Centralizes b.pt Y := by
  simp only [Centralizes, doubleBraiding, Iso.trans_hom]
  have h1 : (β_ b.pt Y).hom ≫ (β_ Y b.pt).hom =
      (∑ j : J, b.π j ≫ b.ι j) ▷ Y ≫ (β_ b.pt Y).hom ≫ (β_ Y b.pt).hom := by
    rw [IsBilimit.total hb]
    simp
  rw [h1, sum_whiskerRight, Preadditive.sum_comp]
  have h2 : ∀ j : J, (b.π j ≫ b.ι j) ▷ Y ≫ (β_ b.pt Y).hom ≫ (β_ Y b.pt).hom =
      (b.π j ≫ b.ι j) ▷ Y := by
    intro j
    have hj : (β_ (f j) Y).hom ≫ (β_ Y (f j)).hom = 𝟙 _ := h j
    rw [comp_whiskerRight, Category.assoc, braiding_comp_naturality_left, reassoc_of% hj]
  rw [Finset.sum_congr rfl fun j _ => h2 j, ← sum_whiskerRight, IsBilimit.total hb,
    id_whiskerRight]

/-! ### Centralizers of classes of objects -/

/-- Membership in a centralizer, unfolded. -/
theorem centralizer_iff {P : ObjectProperty C} {X : C} :
    braidedCentralizer P X ↔ ∀ Y : C, P Y → Centralizes X Y :=
  Iff.rfl

/-- The unit object lies in every centralizer. -/
theorem centralizer_unit (P : ObjectProperty C) : braidedCentralizer P (𝟙_ C) :=
  fun Y _ => Centralizes.unit_left Y

/-- Centralizers are closed under tensor products. -/
theorem centralizer_tensor {P : ObjectProperty C} {X₁ X₂ : C} (h₁ : braidedCentralizer P X₁)
    (h₂ : braidedCentralizer P X₂) : braidedCentralizer P (X₁ ⊗ X₂) :=
  fun Y hY => (h₁ Y hY).tensor_left (h₂ Y hY)

/-- Centralizers are closed under retracts. -/
theorem centralizer_of_retract {P : ObjectProperty C} {X X' : C} (r : Retract X' X)
    (h : braidedCentralizer P X) : braidedCentralizer P X' :=
  fun Y hY => (h Y hY).of_retract r

/-- Centralizers are closed under isomorphisms. -/
theorem centralizer_of_iso {P : ObjectProperty C} {X X' : C} (e : X ≅ X')
    (h : braidedCentralizer P X) : braidedCentralizer P X' :=
  fun Y hY => (h Y hY).of_iso_left e

/-- Centralizers are closed under right duals. -/
theorem centralizer_of_exactPairing {P : ObjectProperty C} {X X' : C} [ExactPairing X X']
    (h : braidedCentralizer P X) : braidedCentralizer P X' :=
  fun Y hY => (h Y hY).dual_left

/-- Centralizers are closed under left duals. -/
theorem centralizer_of_exactPairing_left {P : ObjectProperty C} {X X' : C} [ExactPairing X' X]
    (h : braidedCentralizer P X) : braidedCentralizer P X' :=
  fun Y hY => (h Y hY).of_exactPairing_left

/-- Centralizers are closed under finite direct sums. -/
theorem centralizer_of_isBilimit [Preadditive C] [MonoidalPreadditive C] {P : ObjectProperty C}
    {J : Type*} [Fintype J] {f : J → C} {b : Bicone f} (hb : b.IsBilimit)
    (h : ∀ j, braidedCentralizer P (f j)) : braidedCentralizer P b.pt :=
  fun Y hY => Centralizes.of_isBilimit hb fun j => h j Y hY

/-! ### The Müger centre -/

variable (C) in
/-- The Müger centre is contained in every centralizer. -/
theorem mugerCenter_le_centralizer (P : ObjectProperty C) : mugerCenter C ≤ braidedCentralizer P :=
  braidedCentralizer_antitone le_top

variable (C) in
/-- The Müger centre is the class of all objects exactly when every double braiding is an
identity, that is when the braiding is symmetric. -/
theorem mugerCenter_eq_top_iff :
    mugerCenter C = ⊤ ↔ ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  constructor
  · intro h X Y
    have hX : mugerCenter C X := by rw [h]; trivial
    exact hX Y trivial
  · intro h
    ext X
    exact ⟨fun _ => trivial, fun _ Y _ => h X Y⟩

end CatLib
