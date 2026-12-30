/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:17:58 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryRestriction
public import CatLib.FusionCategory.Pointed.GradedFactorization
public import CatLib.FusionCategory.Pointed.IntrinsicDimension
public import CatLib.FusionCategory.Center.MoritaUnits
public import CatLib.FusionCategory.Center.Subcategory
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Dimension.MoritaCategorical

/-! # Müger factors of a semisimple Drinfeld center

A center admits a pointed factor exactly when restriction of tensor
automorphisms of the identity to inner-trivial classes is faithful and
the residual form on these classes is metric. The complementary factor
is the neutral component for the universal grading. Morita equivalence
preserves both subcategories even without the splitting hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory ClosedSimpleClasses PointedBraiding FusionCenter
open scoped Classical
attribute [local instance] centerRigid fusionOfCenter braidedOfCenter
  Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
universe u v

namespace FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C] [FusionCategory k C]
  [IsFusionCategory k (Center C)] [Fintype (SimpleClass (Center C))]
local notation "P" => invertibles k (Center C)
local notation "N" => FusionGrading.neutralClasses (fusionUniversalGrading k (Center C))
local notation "b" => unitRestriction k C

/-- The obstruction can be tested on the original category using only
identity automorphisms, inner-trivial classes and their residual form. -/
theorem pointed_product_iff :
    letI := finiteUnits k (Center C)
    letI := innerKernelCommGroup k C
    letI := finite_innerKernel k C
    TensorCategory.IsDeligneProduct k (P).multiplication ↔
      Function.Injective (b) ∧
        (fixedInnerForm (hasScalarEnd_unit k (C := Center C))).IsMetric := by
  let := finiteUnits k (Center C)
  let := innerKernelCommGroup k C
  let := finite_innerKernel k C
  exact (pointed_product_iff_metric k).trans (central_metric_iff _)

/-- The order of the universal grading is a product of two kernel orders.
Neither order has to be Morita invariant individually. -/
theorem card_universal_center :
    Nat.card (fusionUniversalGradingGroup k (Center C)) =
      Nat.card (TensorIdentityAut C) * Nat.card (innerHom k C).ker := by
  rw [card_universalGradingGroup_eq_card_units k (isMugerNondegenerate_center_of_fusion k),
    card_central_units_kernel k C]

/-- The FP dimension identity is independent of pointed nondegeneracy. -/
theorem neutral_fpDim :
    (Nat.card (TensorIdentityAut C) : ℝ) * Nat.card (innerHom k C).ker * (N).fpDim =
      fusionGlobalFPDim (C := C) k ^ 2 := by
  rw [← globalFPDim_center_of_fusion, ← centralizer_invertibles k
    (isMugerNondegenerate_center_of_fusion k), ← Nat.cast_mul, ← card_central_units_kernel k C,
    ← fpDim_invertibles k]
  exact (P).fpDim_mul_centralizer_of_ambient_nondegenerate
    (isMugerNondegenerate_center_of_fusion k)

/-- If a pointed factor splits off, the rank and intrinsic dimension
split with a common coefficient determined by the original category. -/
theorem pointed_dimensions (h : TensorCategory.IsDeligneProduct k (P).multiplication) :
    let n := Nat.card (TensorIdentityAut C) ^ 2 * Nat.card (b).flip.ker
    Nat.card (SimpleClass (Center C)) = n * Nat.card (SimpleClass (N).Category) ∧
      TensorCategory.globalDim k C ^ 2 = (n : k) * TensorCategory.globalDim k (N).Category := by
  let := finiteUnits k (Center C)
  have i := ((pointed_product_iff k C).mp h).1
  dsimp only
  rw [← card_central_units_of_injective k C i, ← FusionCategory.intrinsicDim_center_of_isFusion,
    ← centralizer_invertibles k (isMugerNondegenerate_center_of_fusion k)]
  exact pointed_factor_dimensions k ((P).isDeligneProduct_multiplication_iff.mp h)

end FusionCenter

namespace AreCategoricallyMoritaEquivalent

variable {k : Type*} [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [FusionCategory k D] (h : AreCategoricallyMoritaEquivalent.{u,v} k C D)
  [IsFusionCategory k (Center C)] [Fintype (SimpleClass (Center C))]
  [Fintype (SimpleClass (Center D))]
include h

/-- Morita equivalence transports the two distinguished braided subcategories
of the centers, whether or not they are complementary factors. -/
theorem pointed_factors :
    letI := h.center_isFusion_iff.mp inferInstance
    Nonempty (LinearBraidedEquivalence k (invertibles k (Center C)).Category
        (invertibles k (Center D)).Category) ∧
    Nonempty (LinearBraidedEquivalence k (fusionUniversalGrading k (Center C)).neutralClasses.Category
        (fusionUniversalGrading k (Center D)).neutralClasses.Category) := by
  let := h.center_isFusion_iff.mp inferInstance
  obtain ⟨E⟩ := h.equivalentCentersOfFiniteTensor.nonempty_linearBraidedEquivalence
  rw [← centralizer_invertibles k (isMugerNondegenerate_center_of_fusion k),
    ← centralizer_invertibles k (isMugerNondegenerate_center_of_fusion k)]
  exact ⟨⟨E.pointedPart⟩, ⟨E.pointedCentralizer⟩⟩

/-- Multiplication gives a Deligne product in one center exactly when
it does so in the other. -/
theorem pointed_product_iff :
    letI := h.center_isFusion_iff.mp inferInstance
    TensorCategory.IsDeligneProduct k (invertibles k (Center C)).multiplication ↔
      TensorCategory.IsDeligneProduct k (invertibles k (Center D)).multiplication := by
  let := h.center_isFusion_iff.mp inferInstance
  let := finiteUnits k (Center C)
  let := finiteUnits k (Center D)
  rw [pointed_product_iff_metric, pointed_product_iff_metric]
  exact h.equivalentCentersOfFiniteTensor.central_metric_iff

end AreCategoricallyMoritaEquivalent
end CatLib
