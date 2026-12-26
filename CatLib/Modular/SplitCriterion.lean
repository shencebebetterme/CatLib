/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 17:31:08 +08:00
-/
module
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.BraidedAutoequivalence

public import CatLib.Modular.HopfLinkCharacters
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.FusionCategory.Dimension.IntrinsicNonzero
public import CatLib.FusionCategory.Center.PivotalDimensionSquare
public import CatLib.TensorCategory.Ribbon.Spherical
import CatLib.QuantumTopology.RibbonMatrix
import CatLib.TensorCategory.ModularityCriterion.Theorems

/-! # The split Müger criterion in arbitrary characteristic

The characteristic-free criterion keeps the sum of squared ribbon dimensions
as a separate condition. Over an algebraically closed field this sum is the
intrinsic dimension. Its nonvanishing in characteristic zero is R220.
-/

public section
noncomputable section
namespace CatLib
open CategoryTheory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] {C : Type*} [Category* C]

section
variable [IsAlgClosed k] [FusionCategory k C] (p : PivotalStructure C)

/-- The intrinsic dimension of a spherical category is the sum of squared
pivotal dimensions, with no restriction on characteristic. -/
theorem FusionCenter.spherical_dimension_sum [Fintype (SimpleClass C)] (h : p.IsSpherical) :
    categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) =
      ∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2 := by
  rw [categoricalDimOfIso_eq_pivotal_sum k p]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq : pivotalDimension k p (i.repᘁ : C) = pivotalDimension k p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (h i.rep).symm
  rw [eq, pow_two]

end

variable [BraidedFusionCategory k C] (r : RibbonStructure C)

/-- A split ribbon fusion category is modular exactly when the sum of
squared dimensions is nonzero and the Müger centre is trivial. -/
theorem RibbonStructure.isModular_iff_of_split [Fintype (SimpleClass C)] (s : IsSplit k C) :
    r.IsModular k ↔ (∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2) ≠ 0 ∧
      IsMugerNondegenerate C := by
  rw [← QuantumTopology.modularCriterion, ← QuantumTopology.premodularDim,
    ← CatLib.hasTrivialMugerCenter_iff_isMugerNondegenerate]
  exact CatLib.TensorCategory.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter
    k r.θ (QuantumTopology.premodular k r) (fun X h => @s X h)

/-- The intrinsic dimension computes the same sum for any ribbon structure. -/
theorem RibbonStructure.intrinsicDim_eq_sum [IsAlgClosed k] [Fintype (SimpleClass C)] :
    FusionCategory.intrinsicDim k C =
      ∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2 := by
  rw [FusionCategory.intrinsicDim_eq k C (fun i => r.toBraidingTwist.toPivotal.iso.app i.rep)]
  exact spherical_dimension_sum k _ r.isSpherical

theorem RibbonStructure.isModular_iff_intrinsicDim_and_muger [IsAlgClosed k] :
    r.IsModular k ↔ FusionCategory.intrinsicDim k C ≠ 0 ∧ IsMugerNondegenerate C := by
  let := SimpleClass.fintype k C
  rw [r.isModular_iff_of_split k (split_of_isAlgClosed (k := k) (C := C)), r.intrinsicDim_eq_sum k]

end CatLib
