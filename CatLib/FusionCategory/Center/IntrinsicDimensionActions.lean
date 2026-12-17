/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:53:15 +08:00
-/
module

public import CatLib.FusionCategory.Center.IntrinsicDimensionSquare
public import CatLib.FusionCategory.Grading.CategoricalDimension

/-! # Graded and equivariant center dimensions in independent universes -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] centerRigid FusionCategory.center FusionGrading.neutralFusionCategory
variable {k G : Type*} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type*} [Category* C] [FusionCategory k C]

section Grading
variable [Fintype (SimpleClass C)] (γ : FusionGrading k C G)
local notation "B" => γ.Component 1

/-- The graded center formula remains valid for a finite group in any universe. -/
theorem FusionGrading.centerCategoricalDim_of_faithful (hf : γ.IsFaithful)
    (s : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass (Center B), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k s = (Fintype.card G : k)^2 * categoricalDimOfIso k t := by
  let := SimpleClass.fintype k B
  let a := simpleDoubleDualIso (C := C) k
  let b := simpleDoubleDualIso (C := B) k
  rw [center_dimension_square (k := k) (C := C) a s, center_dimension_square (k := k) (C := B) b t, γ.categoricalDim_eq_card_mul_neutral hf a b, mul_pow]

end Grading

section Action
variable [CategoricalGroupAction G C] [TensorGroupAction k G C]
local notation "E" => EquivariantObject G C

/-- The equivariant center formula remains valid for a finite group in any universe. -/
theorem EquivariantObject.centerCategoricalDim_of_action
    (s : ∀ i : SimpleClass (Center C), i.rep ≅ (doubleDual _).obj i.rep)
    (t : ∀ i : SimpleClass (Center E), i.rep ≅ (doubleDual _).obj i.rep) :
    categoricalDimOfIso k t = (Fintype.card G : k)^2 * categoricalDimOfIso k s := by
  let := SimpleClass.fintype k C
  let := SimpleClass.fintype k E
  let a := simpleDoubleDualIso (C := C) k
  let b := simpleDoubleDualIso (C := E) k
  exact EquivariantObject.centerCategoricalDim_of_squares (C := C) k G a b s t
    (center_dimension_square (k := k) (C := C) a s) (center_dimension_square (k := k) (C := E) b t)

end Action
end CatLib
