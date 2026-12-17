/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:24:29 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Dimension.Examples
public import CatLib.FusionCategory.Pointed.CategoricalDimension
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.Models.GradedVec.Twist.GradingGroup

/-! # Module bicategories of pointed fusion categories

For any twist of finite group graded vector spaces, the regular module
represents the unique component, and the invertible lines of the group
account for the entire loop dimension. In particular, this calculation
is independent of the three-cocycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.ModCat
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
universe u v w

/-- Each simple object of a pointed category contributes squared norm one. -/
theorem dimension_of_pointed (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type w) [Category.{v} C] [FusionCategory k C] (pt : IsPointedTensorCategory (C := C)) :
    dimension k (ModCat.{v,w} k C) = (Nat.card (Skeleton C)ˣ : k)⁻¹ := by
  let := SimpleClass.fintype k C
  rw [dimension_eq, FusionCategory.intrinsicDim_eq k C (simpleDoubleDualIso k),
    categoricalDimOfIso_of_pointed pt]

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω)

/-- For the actual category `Vec_G^ω`, the higher dimension of its
bicategory of left modules is the reciprocal of the group order. -/
theorem dimension_twisted :
    dimension k (ModCat.{u,u+1} k (TwistedGradedVec ω hω)) = (Nat.card G : k)⁻¹ := by
  rw [dimension_of_pointed k _ (TwistedGradedVec.pointed ω hω),
    ← Nat.card_congr (TwistedGradedVec.gradingGroupEquiv ω hω).toEquiv]

/-- The dimensions of graded 2-vector spaces and modules over `Vec_G^ω`
are reciprocal. This identity compares dimensions only. -/
theorem dimension_graded_mul_twisted :
    dimension k (GradedTwoVect k G) * dimension k (ModCat.{u,u+1} k (TwistedGradedVec ω hω)) = 1 := by
  rw [GradedTwoVect.dimension_eq, dimension_twisted]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

end CatLib.TwoCategory.ModCat
