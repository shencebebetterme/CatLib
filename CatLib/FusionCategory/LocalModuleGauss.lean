/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:15:10 +08:00
-/
module

public import CatLib.FusionCategory.LocalModuleSMatrix
public import CatLib.Modular.IntegerGaussSumOver

/-! # Dimensions and both Gauss sums under restriction of local modules

The trace formula computes the pairing of each column of the restriction
matrix with the ambient dimension vector. Ce Shen’s vacuum-column argument
from `Center.BranchGauss` then applies to either signed Gauss sum over the
ground field, without using complex conjugation.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical Matrix
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1500000

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (A : C) [MonObj A]
    (h : IsConnectedEtaleAlgebraObject k A) (r : RibbonStructure C)
    (ht : r.θ.hom.app A = 𝟙 A)

local notation "I" => SimpleClass C
local notation "J" => SimpleClass (LocalModules A)
local notation "a" => pivotalDimension k r.toBraidingTwist.toPivotal A
local notation "b" => ribbon k A h r ht
local notation "d" => ribbonSimpleDimensionOver k r
local notation "t" => twistScalar k r
local notation "S" => r.sMatrix k
local notation "B" => branchMatrixOver k A

/-- The dimension in the local category is the dimension of the underlying
object divided by the dimension of the algebra. -/
theorem ribbonScalarDim_eq_div (M : LocalModules A) :
    letI := braidedFusion k A h
    TensorCategory.ribbonScalarDim k (b).θ M =
      TensorCategory.ribbonScalarDim k r.θ M.obj.A / TensorCategory.ribbonScalarDim k r.θ A := by
  let := braidedFusion k A h
  have hn : ribbonTrace k r A (𝟙 A) ≠ 0 := by
    rw [ribbonTrace_id_eq_pivotalDimension]
    exact h.pivotalDimension_ne_zero r ht
  rw [ribbonScalarDim_eq_trace k (b), ribbonScalarDim_eq_trace k r,
    ribbonScalarDim_eq_trace k r, eq_div_iff hn, mul_comm]
  exact (ribbonTrace_forget k A h r ht hn M (𝟙 M)).symm

variable [Fintype (SimpleClass C)]

/-- Restricting a local simple scales its categorical dimension by the
dimension of the algebra. This does not require modularity. -/
theorem branch_dimension_sum (j : J) :
    letI := braidedFusion k A h
    ∑ i : I, d i * B i j =
      (a) * ribbonSimpleDimensionOver k (b) j := by
  let := braidedFusion k A h
  have eq := ribbonScalarDim_eq_div k A h r ht j.rep
  rw [ribbonScalarDim_rep k (b), ribbonScalarDim_eq_trace k r, ribbonScalarDim_eq_trace k r,
    ribbonTrace_id_eq_pivotalDimension, ribbonTrace_id_eq_pivotalDimension,
    eq_div_iff (h.pivotalDimension_ne_zero r ht), mul_comm, pivotalDimension_sum_simples k _ j.rep.obj.A] at eq
  exact (Finset.sum_congr rfl fun i _ => mul_comm ..).trans eq.symm

private theorem signed_twist_sum (hm : r.IsModular k) (ε : ℤˣ) (i : I) :
    ∑ j : I, S i j * t j ^ (ε : ℤ) * d j =
      TensorCategory.gaussSum k r.θ ε * t i ^ (-(ε : ℤ)) * d i := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa only [Units.val_one, zpow_one, zpow_neg_one, gaussSum_eq_positive] using
      sMatrix_positiveGaussSum k r i
  · simpa only [Units.val_neg, Units.val_one, neg_neg, zpow_one, zpow_neg_one,
      gaussSum_eq_negative] using sMatrix_negativeGaussSum k r hm i

variable [Fintype (SimpleClass (LocalModules A))]

/-- The two signed Gauss sums scale by the same factor under restriction.
The proof uses only the vacuum column of the S-matrix intertwiner. -/
theorem gaussSum_restriction_over (hm : r.IsModular k) (ε : ℤˣ) :
    letI := braidedFusion k A h
    TensorCategory.gaussSum k r.θ ε = (a) * TensorCategory.gaussSum k (b).θ ε := by
  let := braidedFusion k A h
  have ha := h.pivotalDimension_ne_zero r ht
  have hS := sMatrix_restriction_over k r A h ht
  let v : J := fusionUnitClass k
  let l := ribbonSimpleDimensionOver k (b)
  let q := twistScalar k (b)
  have tw (n : ℤ) (i : I) (j : J) : t i ^ n * B i j = B i j * q j ^ n := by
    by_cases z : B i j = 0
    · rw [z, mul_zero, zero_mul]
    have eq : t i = q j := mul_right_cancel₀ z
      ((show t i * B i j = B i j * q j from twist_restriction k A h r ht i j).trans (mul_comm ..))
    rw [eq, mul_comm]
  have fix (i : I) : t i ^ (-(ε : ℤ)) * B i v = B i v := by
    rw [tw, show q v = 1 from twistScalar_vacuum_over k (b), one_zpow, mul_one]
  have col (i : I) : ∑ x : I, B x v * S x i = (a) * ∑ j : J, B i j * l j := by
    have e := congrArg (fun M : Matrix I J k => M i v) hS
    dsimp only [Matrix.smul_apply, smul_eq_mul] at e
    rw [Matrix.mul_apply, Matrix.mul_apply] at e
    simp_rw [r.sMatrix_comm k i, (b).sMatrix_comm k _ v,
      show ∀ j, (b).sMatrix k v j = l j from sMatrix_vacuum_over k (b)] at e
    exact (Finset.sum_congr rfl fun x _ => mul_comm ..).trans e
  have vac : ∑ x : I, d x * B x v = (a) := by
    exact (branch_dimension_sum k A h r ht v).trans
      (by rw [show ribbonSimpleDimensionOver k (b) v = 1 from
        ribbonDimension_vacuum_over k (b), mul_one])
  apply mul_left_cancel₀ ha
  calc
    _ = ∑ x : I, B x v * ∑ i : I, S x i * t i ^ (ε : ℤ) * d i := by
      rw [← vac, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [signed_twist_sum k r hm]
      linear_combination -TensorCategory.gaussSum k r.θ ε * d x * fix x
    _ = ∑ i : I, (∑ x : I, B x v * S x i) * t i ^ (ε : ℤ) * d i := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    _ = (a) * ∑ j : J, q j ^ (ε : ℤ) * l j * ∑ i : I, d i * B i j := by
      simp_rw [col]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      linear_combination (a) * l j * d i * tw ε i j
    _ = _ := by
      apply congrArg ((a) * ·)
      rw [gaussSum_eq_integerGaussSumOver, integerGaussSumOver, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [branch_dimension_sum k A h r ht j]
      dsimp only [l, q]
      ring

end CatLib.LocalModules
