/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:41:18 +08:00
-/
module

public import CatLib.TensorCategory.Center.DeligneCenterFull
public import CatLib.TensorCategory.Center.Dimension
public import CatLib.TensorCategory.DeligneDimension
public import CatLib.TensorCategory.InjectiveDimension

/-! # The Drinfeld center commutes with finite Deligne tensor products

This is the center comparison for the enveloping category in EGNO 8.6.3,
in fact for arbitrary finite tensor categories over an algebraically
closed field. By 7.16.6 and multiplicativity the two categories have
equal FP dimension, so the fully faithful comparison is an equivalence
by 6.3.3.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

universe v l
variable {k : Type l} [Field k] [IsAlgClosed k]
    {C D P : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} P]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D] [FiniteTensorCategory k P]
    {E : Type (max (v+1) l)} [Category.{v} E] [FiniteTensorCategory k E]
    (R : DeligneTensorProduct.{v,max (v+1) l} k C D E) [R.tensor.obj.Monoidal]
    (S : DeligneTensorProduct.{v,max (v+1) l} k (Center C) (Center D) P) [S.tensor.obj.Monoidal]

/-- The canonical functor from the product of the centers to the center
of the product is an equivalence, without semisimplicity assumptions. -/
theorem centerComparison_isEquivalence : (R.centerComparison S).IsEquivalence := by
  let := CentralEnd.finiteTensor k C
  let := CentralEnd.finiteTensor k D
  let := CentralEnd.finiteTensor k E
  have := R.centerComparison_isTensorFunctor S
  have := (R.centerComparisonFullyFaithful S).full
  apply (IsTensorFunctor.injectiveDimension k (R.centerComparison S)).2.mp
  rw [S.finiteGlobalFPDim, CentralEnd.globalFPDim_center k C, CentralEnd.globalFPDim_center k D,
    CentralEnd.globalFPDim_center k E, R.finiteGlobalFPDim, mul_pow]

end CatLib.DeligneTensorProduct
