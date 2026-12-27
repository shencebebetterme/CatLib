/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:55:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Branching
public import CatLib.FusionCategory.LocalModuleGauss

/-! # Categorical Gauss sums for local modules -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (ht : r.θ.hom.app A = 𝟙 A)
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (LocalModules A))]
    (nd : IsMugerNondegenerate C)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass (LocalModules A)
local notation "a" => pivotalDimension ℂ r.toBraidingTwist.toPivotal A
local notation "b" => ribbon ℂ A h r ht
local notation "d" => ribbonSimpleDimension r

include nd h ht

theorem algebra_dimension_positive :
    ∃ x : ℝ, 0 < x ∧ (a) = (x : ℂ) :=
  (branch_normalization A h r ht nd).1 (RingEquiv.refl ℂ)

/-- Unnormalized Gauss sums scale by the categorical dimension of the algebra. -/
theorem gaussSum_restriction :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    ribbonGaussSum r = (a) * ribbonGaussSum (b) := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have eq := gaussSum_restriction_over ℂ A h r ht (r.isModular_of_isMugerNondegenerate ℂ nd) 1
  rw [gaussSum_eq_positive ℂ r, gaussSum_eq_positive ℂ (b)] at eq
  exact eq

/-- Kirillov–Ostrik (4.13) in terms of squared ranks. -/
theorem globalDimension_restriction :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    ∑ i : I, d i ^ 2 = (a)^2 * ∑ j : J, ribbonSimpleDimension (b) j ^ 2 := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have m := r.isModular_of_isMugerNondegenerate ℂ nd
  have n := (b).isModular_of_isMugerNondegenerate ℂ (nondegenerate ℂ A h nd)
  have eq := dimension_of_branching ℂ r (b) m n (B := branchMatrixOver ℂ A)
    (by simp only [branch_unit_over ℂ A h, ite_true]) (sMatrix_restriction A h r ht nd).1
  rw [premodularDim_eq_sum_over, premodularDim_eq_sum_over] at eq
  exact eq

/-- The central charges agree for the positive choices of square root,
even if some of the simple dimensions are negative. -/
theorem charge_restriction :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    multiplicativeCentralCharge r = multiplicativeCentralCharge (b) := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  obtain ⟨x,hx,ex⟩ := algebra_dimension_positive A h r ht nd
  rw [multiplicativeCentralCharge,multiplicativeCentralCharge,gaussSum_restriction A h r ht nd,
    ex,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.le,Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hx.ne')]

end CatLib.LocalModules
