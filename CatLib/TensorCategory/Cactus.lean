/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:17:15 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-! # The braided subcategory of a natural crossing satisfying the cactus relation

A crossing satisfying the cactus relation need not be involutive. The objects
whose crossings satisfy the first hexagon also satisfy both versions of the
second hexagon involving that object in the tensor product. They form a
braided monoidal full subcategory. In a rigid ambient category it is closed
under subobjects, quotients and all existing limits and colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

/-- A normalized natural family of crossings with coherent reversal of triples.
Involutivity is not required. -/
structure Cactus (C : Type*) [Category* C] [MonoidalCategory C] where
  σ : ∀ X Y : C, X ⊗ Y ≅ Y ⊗ X
  naturality_left : ∀ {X Y : C} (f : X ⟶ Y) (Z : C),
    f ▷ Z ≫ (σ Y Z).hom = (σ X Z).hom ≫ Z ◁ f
  naturality_right : ∀ (X : C) {Y Z : C} (f : Y ⟶ Z),
    X ◁ f ≫ (σ X Z).hom = (σ X Y).hom ≫ f ▷ X
  unit : ∀ Y, (σ (𝟙_ C) Y).hom = (λ_ Y).hom ≫ (ρ_ Y).inv
  cactus : ∀ X Y Z,
    (σ (X ⊗ Y) Z).hom ≫ Z ◁ (σ X Y).hom =
      (α_ X Y Z).hom ≫ (σ X (Y ⊗ Z)).hom ≫ (σ Y Z).hom ▷ X ≫ (α_ Z Y X).hom

namespace Cactus
attribute [reassoc] naturality_left naturality_right cactus
variable {C : Type*} [Category* C] [MonoidalCategory C] (c : Cactus C)

/-- The objects whose crossings are half-braidings. -/
def good : ObjectProperty C := fun X => ∀ Y Z,
  (α_ X Y Z).hom ≫ (c.σ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
    (c.σ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (c.σ X Z).hom

/-- The reverse hexagon when the distinguished object is the first factor. -/
theorem good_iff_reverse (X : C) : c.good X ↔ ∀ Y Z,
    (α_ X Y Z).inv ≫ (c.σ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (c.σ Y Z).hom ≫ (α_ X Z Y).inv ≫ (c.σ X Z).hom ▷ Y := by
  have e (Y Z : C) :
      ((α_ X Y Z).inv ≫ (c.σ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
        X ◁ (c.σ Y Z).hom ≫ (α_ X Z Y).inv ≫ (c.σ X Z).hom ▷ Y) ↔
      (α_ X Z Y).hom ≫ (c.σ X (Z ⊗ Y)).hom ≫ (α_ Z Y X).hom =
        (c.σ X Z).hom ▷ Y ≫ (α_ Z X Y).hom ≫ Z ◁ (c.σ X Y).hom := by
    rw [← cancel_mono ((α_ Z X Y).hom ≫ Z ◁ (c.σ X Y).hom)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, c.cactus, ← c.naturality_right_assoc,
      cancel_epi]
    rw [← cancel_epi (α_ X Z Y).hom]
    simp only [Iso.hom_inv_id_assoc]
  exact ⟨fun h Y Z => (e Y Z).mpr (h Z Y), fun h Y Z => (e Z Y).mp (h Z Y)⟩

/-- The equivalent reverse hexagon with the distinguished object second. -/
theorem good_iff_reverse_right (X : C) : c.good X ↔ ∀ Y Z,
    (α_ Y X Z).inv ≫ (c.σ (Y ⊗ X) Z).hom ≫ (α_ Z Y X).inv =
      Y ◁ (c.σ X Z).hom ≫ (α_ Y Z X).inv ≫ (c.σ Y Z).hom ▷ X := by
  unfold good
  refine forall_congr' fun Y => forall_congr' fun Z => ?_
  have eq := c.cactus X Y Z
  rw [← c.naturality_left] at eq
  symm
  rw [← cancel_epi ((c.σ X Y).hom ▷ Z ≫ (α_ Y X Z).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% eq, Iso.hom_inv_id,
    Category.comp_id]
  rw [← cancel_mono ((c.σ Y Z).inv ▷ X), ← cancel_mono (α_ Y Z X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hom_inv_whiskerRight_assoc]

theorem good_iff_monoidal (X : C) : c.good X ↔ ∀ Y Z,
    (c.σ X (Y ⊗ Z)).hom = (α_ X Y Z).inv ≫ (c.σ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ (c.σ X Z).hom ≫ (α_ Y Z X).inv := by
  unfold good
  refine forall_congr' fun Y => forall_congr' fun Z => ?_
  symm
  rw [← cancel_epi (α_ X Y Z).hom, ← cancel_mono (α_ Y Z X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Iso.hom_inv_id_assoc, Category.comp_id]

/-- Good objects lift canonically to the Drinfeld center. -/
def central {X : C} (h : c.good X) : Center C :=
  ⟨X, { β := c.σ X
        monoidal := (c.good_iff_monoidal X).mp h
        naturality := c.naturality_right X }⟩

theorem good_unit : c.good (𝟙_ C) := by
  intro Y Z
  rw [c.unit, c.unit, c.unit]
  monoidal

theorem tensor_left {X : C} (h : c.good X) (Y Z : C) :
    (c.σ (X ⊗ Y) Z).hom =
      (α_ X Y Z).hom ≫ X ◁ (c.σ Y Z).hom ≫ (α_ X Z Y).inv ≫
        (c.σ X Z).hom ▷ Y ≫ (α_ Z X Y).hom := by
  apply (cancel_epi (α_ X Y Z).inv).mp
  apply (cancel_mono (α_ Z X Y).inv).mp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id,
    (c.good_iff_reverse X).mp h Y Z]

theorem good_tensor {X Y : C} (hx : c.good X) (hy : c.good Y) : c.good (X ⊗ Y) := by
  let B := (Center.tensorObj (c.central hx) (c.central hy)).2
  have e (Z : C) : (c.σ (X ⊗ Y) Z).hom = (B.β Z).hom := c.tensor_left hx Y Z
  rw [good_iff_monoidal]
  intro Z W
  rw [e, e, e]
  exact B.monoidal Z W

instance : c.good.IsMonoidal where
  prop_unit := c.good_unit
  prop_tensor _ _ := c.good_tensor

/-- The original crossing is a braiding on the full subcategory of good objects. -/
instance braided : BraidedCategory c.good.FullSubcategory where
  braiding X Y := c.good.isoMk (c.σ X.obj Y.obj)
  braiding_naturality_left f Z := c.good.ι.map_injective (c.naturality_left f.hom Z.obj)
  braiding_naturality_right X {_ _} f := c.good.ι.map_injective (c.naturality_right X.obj f.hom)
  hexagon_forward X Y Z := c.good.ι.map_injective (X.property Y.obj Z.obj)
  hexagon_reverse X Y Z :=
    c.good.ι.map_injective ((c.good_iff_reverse X.obj).mp X.property Y.obj Z.obj)

section Closure

private def composite (X Y Z : C) : X ⊗ (Y ⊗ Z) ⟶ (Y ⊗ Z) ⊗ X :=
  (α_ X Y Z).inv ≫ (c.σ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
    Y ◁ (c.σ X Z).hom ≫ (α_ Y Z X).inv

private theorem composite_natural {X W : C} (f : X ⟶ W) (Y Z : C) :
    f ▷ (Y ⊗ Z) ≫ c.composite W Y Z = c.composite X Y Z ≫ (Y ⊗ Z) ◁ f := by
  unfold composite
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, c.naturality_left,
    comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, c.naturality_left, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right]
  simp only [Category.assoc]

private theorem good_iff_composite (X : C) : c.good X ↔ ∀ Y Z,
    (c.σ X (Y ⊗ Z)).hom = c.composite X Y Z := c.good_iff_monoidal X

instance [RightRigidCategory C] : c.good.IsClosedUnderSubobjects where
  prop_of_mono {X W} f _ h := by
    rw [good_iff_composite]
    intro Y Z
    let := (tensorLeftAdjunction (Y ⊗ Z) (Y ⊗ Z)ᘁ).isRightAdjoint
    have : Mono ((Y ⊗ Z) ◁ f) := (tensorLeft (Y ⊗ Z)).map_mono f
    rw [← cancel_mono ((Y ⊗ Z) ◁ f), ← c.naturality_left, ← c.composite_natural,
      (c.good_iff_composite W).mp h]

instance [RightRigidCategory C] : c.good.IsClosedUnderQuotients where
  prop_of_epi {X W} f _ h := by
    rw [good_iff_composite]
    intro Y Z
    have : Epi (f ▷ (Y ⊗ Z)) := (tensorRight (Y ⊗ Z)).map_epi f
    rw [← cancel_epi (f ▷ (Y ⊗ Z)), c.naturality_left, c.composite_natural,
      (c.good_iff_composite X).mp h]

instance [RightRigidCategory C] : c.good.IsStableUnderRetracts where
  of_retract r h := c.good.prop_of_mono r.i h

instance [RightRigidCategory C] (J : Type*) [Category* J] :
    c.good.IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro X ⟨p⟩
    rw [good_iff_composite]
    intro Y Z
    let := (tensorLeftAdjunction (Y ⊗ Z) (Y ⊗ Z)ᘁ).isRightAdjoint
    apply (isLimitOfPreserves (tensorLeft (Y ⊗ Z)) p.isLimit).hom_ext
    intro j
    change _ ≫ (Y ⊗ Z) ◁ (p.π.app j) = _ ≫ (Y ⊗ Z) ◁ (p.π.app j)
    rw [← c.naturality_left, ← c.composite_natural,
      (c.good_iff_composite _).mp (p.prop_diag_obj j)]

instance [RightRigidCategory C] (J : Type*) [Category* J] :
    c.good.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    rw [good_iff_composite]
    intro Y Z
    apply (isColimitOfPreserves (tensorRight (Y ⊗ Z)) p.isColimit).hom_ext
    intro j
    change p.ι.app j ▷ (Y ⊗ Z) ≫ _ = p.ι.app j ▷ (Y ⊗ Z) ≫ _
    erw [c.naturality_left (p.ι.app j), c.composite_natural (p.ι.app j),
      (c.good_iff_composite _).mp (p.prop_diag_obj j)]

instance [RightRigidCategory C] : c.good.IsClosedUnderFiniteProducts where
instance [RightRigidCategory C] : c.good.IsClosedUnderFiniteCoproducts where

theorem good_biproduct [RightRigidCategory C] [HasZeroMorphisms C] {I : Type*}
    {V : I → C} [HasBiproduct V] (h : ∀ i, c.good (V i)) : c.good (⨁ V) :=
  c.good.prop_of_isLimit (biproduct.isLimit V) (fun i => h i.as)

theorem good_biprod [RightRigidCategory C] [HasZeroMorphisms C] {X Y : C}
    [HasBinaryBiproduct X Y] (hx : c.good X) (hy : c.good Y) : c.good (X ⊞ Y) :=
  c.good.prop_of_isLimit_binaryFan (BinaryBiproduct.isLimit X Y) hx hy

end Closure
end Cactus
end CatLib
