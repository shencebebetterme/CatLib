/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:58:53 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CategoricalDimension
public import CatLib.FusionCategory.Pointed.Muger
public import CatLib.GroupTheory.PreMetricOrder
public import CatLib.FusionCategory.Dimension.MugerDecomposition

/-! # Intrinsic dimension and rank after splitting a pointed factor

The order of the group of invertibles is automatically nonzero in
the coefficient field. No pivotal structure is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory TensorCategory
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]

section
variable [FusionCategory k C] [Fintype (SimpleClass C)]

omit [Fintype (SimpleClass C)] in
theorem rank_invertibles :
    Nat.card (SimpleClass (invertibles k C).Category) = Nat.card (Skeleton C)ˣ :=
  Nat.card_congr ((invertibles k C).simpleEquiv.trans (invertibleLabelsEquiv k))

theorem intrinsicDim_invertibles :
    globalDim k (invertibles k C).Category = (Nat.card (Skeleton C)ˣ : k) := by
  let := FusionCategory.simpleUnit (k := k) (C := (invertibles k C).Category)
  have pt := invertibles_pointed k C
  rw [FusionCategory.intrinsicDim_of_pointed pt,
    ← Nat.card_congr (simpleClassEquivTensorUnits pt),rank_invertibles]

end

variable [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
local notation "P" => invertibles k C

/-- The cardinality of a nondegenerate pointed part survives reduction
to the coefficient field. This follows from its polar pairing alone. -/
theorem card_units_ne_zero_of_nondegenerate (nd : IsMugerNondegenerate (P).Category) :
    (Nat.card (Skeleton C)ˣ : k) ≠ 0 := by
  let := PointedBraiding.finiteUnits k C
  exact ((invertibles_nondegenerate_iff_metric k).mp nd).card_ne_zero

/-- An exact rank and dimension formula for the complementary factor. -/
theorem pointed_factor_dimensions (nd : IsMugerNondegenerate (P).Category) :
    Nat.card (SimpleClass C) = Nat.card (Skeleton C)ˣ * Nat.card (SimpleClass (P).centralizer.Category) ∧
    globalDim k C = (Nat.card (Skeleton C)ˣ : k) * globalDim k (P).centralizer.Category := by
  constructor
  · rw [← rank_invertibles k, (P).rank_mul_centralizer_of_nondegenerate nd]
  · rw [intrinsicDim_mul_centralizer k (P) nd,intrinsicDim_invertibles]

end CatLib.ClosedSimpleClasses
