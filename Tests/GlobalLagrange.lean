/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:05:07 +08:00
-/
import CatLib.FusionCategory.Dimension.DominantGlobalIndex
import CatLib.FusionCategory.SmallGlobal.Six

/-! # Global dimension divisibility without a pivotal structure -/

open CategoryTheory CatLib FusionCenter

variable {C D : Type*} [Category.{0} C] [Category.{0} D]
    [FusionCategory ℂ C] [FusionCategory ℂ D]

example (S : ClosedSimpleClasses ℂ C) :
    IsIntegral ℤ ((⊤ : ClosedSimpleClasses ℂ C).categoricalDim / S.categoricalDim) :=
  S.categoricalIndex_isIntegral

example (F : C ⥤ D) [F.Additive] [F.Linear ℂ] [F.Monoidal] (dom : IsDominant F) :
    IsIntegral ℤ ((⊤ : ClosedSimpleClasses ℂ C).categoricalDim /
      (⊤ : ClosedSimpleClasses ℂ D).categoricalDim) := by
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ D
  rw [ClosedSimpleClasses.categoricalDim_top (simpleDoubleDualIso ℂ),
    ClosedSimpleClasses.categoricalDim_top (simpleDoubleDualIso ℂ)]
  exact dom.globalIndex_isIntegral F _ _

#print axioms ClosedSimpleClasses.restrictedTransfer_comp
#print axioms ClosedSimpleClasses.restrictedTransfer_square
#print axioms ClosedSimpleClasses.restrictedTransfer_trace
#print axioms ClosedSimpleClasses.restrictedCodegree_quotient
#print axioms ClosedSimpleClasses.pivotalIndex_isIntegral
#print axioms ClosedSimpleClasses.globalIndex_isIntegral
#print axioms ClosedSimpleClasses.categoricalIndex_isIntegral
#print axioms ClosedSimpleClasses.intrinsicIndex_isIntegral
#print axioms globalLagrange
#print axioms HaveEquivalentCenters.globalDimension
#print axioms IsDominant.globalIndex_isIntegral

-- Theorems 4.14 and 4.2. Spherical dimension six and seven.
#print axioms Codegree.joint_degree_bound
#print axioms SmallGlobal.bounds
#print axioms SmallGlobal.quadratic
#print axioms SmallGlobal.discriminant
#print axioms SmallGlobal.quadratic_sum
#print axioms SmallGlobal.six
#print axioms SmallGlobal.seven
