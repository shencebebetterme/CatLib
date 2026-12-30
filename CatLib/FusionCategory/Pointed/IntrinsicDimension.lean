/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:58:53 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.CategoricalDimension
public import CatLib.FusionCategory.Pointed.Muger
public import CatLib.FusionCategory.Dimension.ExteriorProduct
public import CatLib.FusionCategory.MugerDecomposition

/-! # Intrinsic dimension and rank after splitting a pointed factor

The formulas only require that the order of the group of invertibles
is nonzero in the coefficient field. No pivotal structure is assumed.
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

/-- A nondegenerate factor of nonzero dimension and its centralizer
contribute multiplicatively to intrinsic global dimension. -/
theorem intrinsicDim_mul_centralizer (S : ClosedSimpleClasses k C)
    (nd : IsMugerNondegenerate S.Category) (nz : globalDim k S.Category ≠ 0) :
    globalDim k C = globalDim k S.Category * globalDim k S.centralizer.Category :=
  (S.multiplication_factorization nd nz).1.globalDim_eq_mul

/-- An exact rank and dimension formula for the complementary factor. -/
theorem pointed_factor_dimensions (nd : IsMugerNondegenerate (P).Category)
    (nz : (Nat.card (Skeleton C)ˣ : k) ≠ 0) :
    Nat.card (SimpleClass C) = Nat.card (Skeleton C)ˣ * Nat.card (SimpleClass (P).centralizer.Category) ∧
    globalDim k C = (Nat.card (Skeleton C)ˣ : k) * globalDim k (P).centralizer.Category := by
  have d : globalDim k (P).Category ≠ 0 := by rw [intrinsicDim_invertibles]; exact nz
  constructor
  · rw [← rank_invertibles k,← Nat.card_prod]
    exact Nat.card_congr ((P).multiplicationEquivOfNonzero nd d).symm
  · rw [intrinsicDim_mul_centralizer k (P) nd d,intrinsicDim_invertibles]

end CatLib.ClosedSimpleClasses
