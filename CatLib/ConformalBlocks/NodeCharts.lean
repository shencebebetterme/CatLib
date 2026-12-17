/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:40:27 +08:00
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Local algebra of changes of chart at nodes -/

@[expose] public section
namespace CatLib.ConformalBlocks

/-- For arbitrary nonlinear branch coordinates the bidegree (1,1) coefficient
of their product is the product of their linear coefficients. In a plumbing
equation this is the change of the first-order smoothing parameter. -/
theorem plumbing_mixed_first_jet {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.coeff 1 (PowerSeries.coeff 1
      (PowerSeries.C f * PowerSeries.map PowerSeries.C g)) =
      PowerSeries.coeff 1 f * PowerSeries.coeff 1 g := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mul_C]

/-- Two affine plumbing equations may be imposed in either order. The
comparison is an algebra isomorphism over the original coefficient ring. -/
noncomputable def swapPlumbingEquations {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x y q u v s : A) :=
  DoubleQuot.quotQuotEquivCommₐ R (Ideal.span {x*y-q}) (Ideal.span {u*v-s})

/-- Swapping the order of the two node equations fixes the image of every
original function in the two-node chart. -/
theorem swapPlumbingEquations_mk {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (x y q u v s a : A) :
    swapPlumbingEquations (R:=R) x y q u v s
      (DoubleQuot.quotQuotMkₐ R (Ideal.span {x*y-q}) (Ideal.span {u*v-s}) a) =
      DoubleQuot.quotQuotMkₐ R (Ideal.span {u*v-s}) (Ideal.span {x*y-q}) a := by
  exact DFunLike.congr_fun (DoubleQuot.quotQuotEquivComm_comp_quotQuotMkₐ R _ _) a

end CatLib.ConformalBlocks
