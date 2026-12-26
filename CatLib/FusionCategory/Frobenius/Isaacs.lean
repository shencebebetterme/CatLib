/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:17:01 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntrinsicStatement
public import CatLib.FusionCategory.Frobenius.Braided
public import CatLib.FusionCategory.Dimension.CodegreeDNumber

/-! # The 1-Isaacs consequence of Theorem 1.1

Burciu, Palcoux and Shen, §1. A complex ring character takes integral
values on the whole Grothendieck ring. The pivotal clause therefore
gives the desired product even for a character on a noncommutative
fusion ring and a nonspherical pivot.
-/

@[expose] public section
namespace CatLib.Frobenius.Palcoux
open CategoryTheory FusionCenter External
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (p : PivotalStructure C) (χ : GrothendieckRing C →+* ℂ) (X : C)

/-- The numerator may use any virtual class, independently of the
simple object whose pivotal dimension occurs in the denominator. -/
theorem isaacs_of_pivotal_ratio (x : GrothendieckRing C)
    (h : IsIntegral ℤ (TensorCategory.globalDim ℂ C / pivotalDimension ℂ p X)) :
    IsIntegral ℤ (TensorCategory.globalDim ℂ C * χ x / pivotalDimension ℂ p X) := by
  let := SimpleClass.fintype ℂ C
  rw [← div_mul_eq_mul_div]
  exact h.mul (grothendieck_character_isIntegral χ x)

variable [Simple X]

/-- The 1-Isaacs assertion for the class of a simple object. -/
theorem one_isaacs_of_references (eg : EsnaultGroechenig) (pure : PureBraids)
    (sec : OrderedForms) (inj : OrderedBoundary) :
    IsIntegral ℤ (TensorCategory.globalDim ℂ C * χ (GrothendieckRing.of X) / pivotalDimension ℂ p X) :=
  isaacs_of_pivotal_ratio p χ X _ ((theorem11_intrinsic X eg pure sec inj).2.2 p)

/-- Any braided fusion category satisfies this assertion independently
of the four geometric comparisons. -/
theorem one_isaacs_braided [BraidedCategory C] :
    IsIntegral ℤ (TensorCategory.globalDim ℂ C * χ (GrothendieckRing.of X) / pivotalDimension ℂ p X) :=
  isaacs_of_pivotal_ratio p χ X _
    ((intrinsic_iff.mpr (divisibility_of_braided C) X).2.2 p)

/-- The same unconditional conclusion holds in the pointed case. -/
theorem one_isaacs_pointed (pt : IsPointedTensorCategory (C := C)) :
    IsIntegral ℤ (TensorCategory.globalDim ℂ C * χ (GrothendieckRing.of X) / pivotalDimension ℂ p X) :=
  isaacs_of_pivotal_ratio p χ X _
    ((intrinsic_iff.mpr (divisibility_of_pointed pt) X).2.2 p)

end CatLib.Frobenius.Palcoux
