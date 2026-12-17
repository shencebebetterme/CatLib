/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:00:29 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CategoricalGroupPresentation
public import CatLib.CategoryTheory.Monoidal.CategoricalGroupScalar
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-! # The twisted associator extracted from a categorical group (EGNO 2.11.5)

Equation (2.53) is the pentagon evaluated on scalars. The triangle also keeps
track of the unit comparison needed when the cocycle is not normalized.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsCategoricalGroup
open CategoryTheory MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (h : IsCategoricalGroup C) (s : Skeletal C)

/-- The object group acts on the automorphisms of the unit by left tensoring,
expressed in the coordinates given by right tensoring. -/
def coefficientAction : letI := h.groupOfSkeletal s
    C →* MulAut (Aut (𝟙_ C)) :=
  letI := h.groupOfSkeletal s
  { toFun := h.action
    map_one' := h.action_one s
    map_mul' := h.action_mul s }

/-- The coefficient of the associator in the coordinates of the unit. -/
def associatorScalar (X Y Z : C) : Aut (𝟙_ C) :=
  h.scalar s (α_ X Y Z).hom

/-- Applying the scalar map to Mac Lane's pentagon gives the twisted cocycle law. -/
theorem associatorScalar_cocycle :
    letI := h.groupOfSkeletal s
    IsTwistedThreeCocycle (h.coefficientAction s) (h.associatorScalar s) := by
  let := h.groupOfSkeletal s
  intro W X Y Z
  have p := congrArg (h.scalar s) (pentagon W X Y Z).symm
  rw [scalar_comp, scalar_comp, scalar_comp, scalar_whiskerRight, scalar_whiskerLeft,
    ← mul_assoc] at p
  exact p

/-- A skeletal categorical group supplies all data of a presentation. -/
def presentation : CategoricalGroupPresentation.{u,v} where
  G := C
  group := h.groupOfSkeletal s
  A := Aut (𝟙_ C)
  ρ := h.coefficientAction s
  ω := h.associatorScalar s
  cocycle := h.associatorScalar_cocycle s

/-- The two unitors enter exactly once in the scalar triangle. -/
theorem scalar_triangle (X Y : C) :
    h.associatorScalar s X (𝟙_ C) Y * h.action X (h.scalar s (λ_ Y).hom) =
      h.scalar s (ρ_ X).hom := by
  have t := congrArg (h.scalar s) (triangle X Y)
  rw [scalar_comp, scalar_whiskerLeft, scalar_whiskerRight] at t
  exact t

/-- The multiplication of the chosen unit in the original category. -/
def unitScalar : Aut (𝟙_ C) := h.scalar s (λ_ (𝟙_ C)).hom

theorem model_leftUnitor (X : C) :
    (h.associatorScalar s (𝟙_ C) (𝟙_ C) X)⁻¹ =
      (h.unitScalar s)⁻¹ * h.scalar s (λ_ X).hom := by
  have t := h.scalar_triangle s (𝟙_ C) X
  rw [h.action_one s, MulAut.one_apply, ← unitors_equal] at t
  unfold unitScalar
  rw [← t, mul_inv_rev, mul_comm, mul_inv_cancel_left]

theorem model_rightUnitor (X : C) :
    h.associatorScalar s X (𝟙_ C) (𝟙_ C) =
      h.action X ((h.unitScalar s)⁻¹) * h.scalar s (ρ_ X).hom := by
  unfold unitScalar
  rw [← h.scalar_triangle s X (𝟙_ C), map_inv, mul_left_comm, inv_mul_cancel, mul_one]

end CatLib.IsCategoricalGroup
