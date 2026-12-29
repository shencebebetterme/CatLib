/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:16:32 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.PositivePivot
public import CatLib.FusionCategory.Frobenius.ModularPullback
public import CatLib.TensorCategory.Ribbon.EquivalenceTransport
public import CatLib.Modular.DataEquiv

/-! # Testing preservation of twists by simple dimensions

The dimensions need not be positive. Pulling back along a linear
braided equivalence reduces the test to uniqueness of a pivotal
structure with prescribed simple dimensions.
-/

@[expose] public section
namespace CatLib
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {C D : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    [Category* D] [BraidedFusionCategory ℂ D]

theorem RibbonStructure.ext_of_dimensions (r s : RibbonStructure C)
    (h : ∀ i, ribbonSimpleDimension r i = ribbonSimpleDimension s i) : r = s := by
  have w := PivotalStructure.ext_of_simple_dimensions r.toBraidingTwist.toPivotal
    s.toBraidingTwist.toPivotal h
  have v : r.toBraidingTwist = s.toBraidingTwist :=
    (braidingTwistEquivPivotal C).injective w
  cases r
  cases s
  cases v
  rfl

theorem LinearBraidedEquivalence.preservesTwist_iff_dimensions
    (E : LinearBraidedEquivalence ℂ C D) (r : RibbonStructure C) (s : RibbonStructure D) :
    TensorCategory.PreservesTwist E.equiv.functor r.θ s.θ ↔
      ∀ i, ribbonSimpleDimension r i =
        ribbonSimpleDimension s (SimpleClass.mapEquivalence E.equiv.functor i) := by
  constructor
  · intro h
    exact (ModularDataEquiv.ofPreservesTwist ℂ r s E h).dimension
  · intro h
    apply (RibbonStructure.pullback_eq_iff E.equiv.functor r s).mp
    apply RibbonStructure.ext_of_dimensions
    intro i
    exact (Frobenius.dimension_pullback_of_iso ℂ E.equiv s
      (SimpleClass.mapRepIso E.equiv.functor i).symm).trans (h i).symm

end CatLib
