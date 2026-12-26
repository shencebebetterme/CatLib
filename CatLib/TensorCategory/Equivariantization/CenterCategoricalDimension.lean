/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:02:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.IntrinsicDimension
public import CatLib.TensorCategory.Equivariantization.CategoricalDimension
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.FusionCategory.Center.BraidedDimensionSquare

/-! # Intrinsic dimensions of equivariantized centers (EGNO 8.23.13)

The equivariantization formula is valid without pivotality. Combining it with
the intrinsic center square gives the center formula for arbitrary actions.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid FusionCategory.center fusionCategory_center
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (G : Type*) [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
local notation "E" => EquivariantObject G C
local notation "s" => simpleDoubleDualIso (C := C) k
local notation "t" => simpleDoubleDualIso (C := E) k

/-- Squaring the intrinsic equivariantization dimension proves (8.23.13)
from the two instances of the center dimension formula. -/
theorem centerCategoricalDim_of_squares
    (a : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (b : ∀ i : SimpleClass E, i.rep ≅ (doubleDual E).obj i.rep)
    (sc : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (tc : ∀ i : SimpleClass (Center E), i.rep ≅ (doubleDual (Center E)).obj i.rep)
    (hc : categoricalDimOfIso k sc = (categoricalDimOfIso k a)^2)
    (he : categoricalDimOfIso k tc = (categoricalDimOfIso k b)^2) :
    categoricalDimOfIso k tc = (Fintype.card G : k)^2 * categoricalDimOfIso k sc := by
  rw [hc, he, globalCategoricalDim k G C a b, mul_pow]

variable {k G} in
/-- The equivariant center formula for a finite group in any universe. -/
theorem centerCategoricalDim_of_action
    (sc : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (tc : ∀ i : SimpleClass (Center E), i.rep ≅ (doubleDual (Center E)).obj i.rep) :
    categoricalDimOfIso k tc = (Fintype.card G : k)^2 * categoricalDimOfIso k sc := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k E
  exact centerCategoricalDim_of_squares (C := C) k G s t sc tc
    (center_dimension_square (C := C) (k := k) s sc) (center_dimension_square (C := E) (k := k) t tc)

-- Preserve the named pivot arguments for existing callers.
set_option linter.unusedVariables false in
/-- Two arbitrary, independently chosen pivots suffice. They need not be
spherical and the action need not preserve either of them. -/
theorem centerCategoricalDim_of_pivotal (p : PivotalStructure C) (q : PivotalStructure E)
    (sc : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (tc : ∀ i : SimpleClass (Center E), i.rep ≅ (doubleDual (Center E)).obj i.rep) :
    categoricalDimOfIso k tc = (Fintype.card G : k)^2 * categoricalDimOfIso k sc :=
  centerCategoricalDim_of_action (C := C) (k := k) (G := G) sc tc

/-- Braided source and equivariantization also suffice, even in the absence
of supplied pivotal structures. -/
theorem centerCategoricalDim_of_braided [BraidedCategory C] [BraidedCategory E]
    (sc : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual (Center C)).obj i.rep)
    (tc : ∀ i : SimpleClass (Center E), i.rep ≅ (doubleDual (Center E)).obj i.rep) :
    categoricalDimOfIso k tc = (Fintype.card G : k)^2 * categoricalDimOfIso k sc :=
  centerCategoricalDim_of_action (C := C) (k := k) (G := G) sc tc

end CatLib.EquivariantObject
