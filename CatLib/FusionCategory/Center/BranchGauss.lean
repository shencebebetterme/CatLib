/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:55:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Branching

/-! # Categorical Gauss sums for local modules -/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical Matrix ComplexConjugate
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
local notation "B" => branchMatrix A
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "a" => pivotalDimension ℂ r.toBraidingTwist.toPivotal A
local notation "S" => r.sMatrix ℂ
local notation "b" => ribbon ℂ A h r ht

local notation "d" => ribbonSimpleDimension r
local notation "t" => twistScalar ℂ r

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
  let v : J := fusionUnitClass ℂ
  let l := ribbonSimpleDimension (b)
  let q := twistScalar ℂ (b)
  have tw (i : I) (j : J) : t i * B i j = B i j * q j :=
    twist_restriction ℂ A h r ht i j
  have fix (i : I) : t i * B i v = B i v := by
    rw [tw,show q v = 1 from twistScalar_vacuum_over ℂ (b),mul_one]
  have col (i : I) : ∑ k : I, B k v * S k i = (a) * ∑ j : J, B i j * l j := by
    have e := congrArg (fun M : Matrix I J ℂ => M i v) (sMatrix_restriction A h r ht nd).1
    dsimp only [Matrix.smul_apply,smul_eq_mul] at e
    rw [Matrix.mul_apply, Matrix.mul_apply] at e
    simp_rw [r.sMatrix_comm ℂ i, (b).sMatrix_comm ℂ _ v, show ∀ j, (b).sMatrix ℂ v j = l j from
      sMatrix_vacuum_over ℂ (b),mul_comm _ (B _ v)] at e
    exact e
  have vac : ∑ k : I, d k * B k v = (a) := by
    rw [branch_dimension_sum A h r ht nd,show ribbonSimpleDimension (b) v = 1 from
      ribbonDimension_vacuum_over ℂ (b),mul_one]
  obtain ⟨x,hx,ex⟩ := algebra_dimension_positive A h r ht nd
  apply mul_left_cancel₀ (show (a) ≠ 0 by rw [ex]; exact Complex.ofReal_ne_zero.mpr hx.ne')
  calc
    _ = ∑ k : I, B k v * ∑ i : I, S k i * t i * d i := by
      rw [← vac,Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have e := sMatrix_twist_dimension_sum r k
      simp only [ribbonTrace_id_eq_ribbonSimpleDimension] at e
      change t k * _ = ribbonGaussSum r * d k at e
      rw [mul_assoc, mul_comm (B k v), ← mul_assoc, mul_comm (d k), ← e, mul_comm, ← mul_assoc,
        mul_comm (B k v),fix]
    _ = ∑ i : I, (∑ k : I, B k v * S k i) * t i * d i := by
      simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = (a) * ∑ j : J, q j * l j * ∑ i : I, d i * B i j := by
      simp_rw [col]
      simp only [Finset.mul_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      linear_combination (a) * l j * d i * tw i j
    _ = _ := by
      apply congrArg ((a) * ·)
      conv_rhs => rw [ribbonGaussSum,Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [branch_dimension_sum A h r ht nd]
      dsimp only [l,q]
      ring

/-- Kirillov–Ostrik (4.13) in terms of squared ranks. -/
theorem globalDimension_restriction :
    letI := braidedFusion ℂ A h
    letI := (braidedFusion ℂ A h).rigid
    ∑ i : I, d i ^ 2 = (a)^2 * ∑ j : J, ribbonSimpleDimension (b) j ^ 2 := by
  let := braidedFusion ℂ A h
  let := (braidedFusion ℂ A h).rigid
  have m := r.isModular_of_isMugerNondegenerate ℂ nd
  have n := (b).isModular_of_isMugerNondegenerate ℂ (nondegenerate ℂ A h nd)
  obtain ⟨x,_,ex⟩ := algebra_dimension_positive A h r ht nd
  rw [← gaussSum_mul_conj r m, ← gaussSum_mul_conj (b) n,gaussSum_restriction A h r ht nd,
    ex,map_mul,Complex.conj_ofReal]
  ring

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
