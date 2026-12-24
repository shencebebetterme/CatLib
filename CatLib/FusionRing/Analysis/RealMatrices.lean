/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:49:40 +08:00
-/
module

public import CatLib.FusionRing.Analysis.WeightedFourier
public import CatLib.LinearAlgebra.PositiveMatrix

/-! # Regular matrices of a real nonnegative fusion basis

The unit summand in a product with the dual prevents zero products.
This gives strict positivity of right multiplication by any element
with strictly positive coefficients, even for nonintegral bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionAlgebraBasis
open scoped Classical
open Finset Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {I A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] (B : FusionAlgebraBasis I A)
local notation "b" => B.basis

theorem coeff_one (i j : I) : B.coeff B.unit i j = if i = j then 1 else 0 := by
  simp [coeff,B.basis_unit,Finsupp.single_apply,apply_ite Complex.re]

theorem coeff_unit (i j : I) : B.coeff i j B.unit = if i = B.dual j then 1 else 0 := by
  simp [coeff,B.unit_coeff,apply_ite Complex.re]

def left (i : I) : Matrix I I ℝ := Matrix.of fun k j => B.coeff i j k

def right (j : I) : Matrix I I ℝ := Matrix.of fun k i => B.coeff i j k

theorem left_apply (i k j : I) : B.left i k j = B.coeff i j k := rfl

theorem right_apply (j k i : I) : B.right j k i = B.coeff i j k := rfl

variable [Fintype I]

theorem coeff_assoc (i j k l : I) :
    ∑ s, B.coeff i j s * B.coeff s k l = ∑ s, B.coeff j k s * B.coeff i s l := by
  have e : (b).repr ((b i * b j) * b k) l = (b).repr (b i * (b j * b k)) l := by rw [mul_assoc]
  rw [B.expand i j,B.expand j k] at e
  simp only [sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,map_sum,map_smul,
    sum_apply',Finsupp.smul_apply,smul_eq_mul,B.coeff_eq] at e
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_mul] using e

theorem left_right (i j : I) : B.left i * B.right j = B.right j * B.left i := by
  ext k l
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [left_apply,right_apply,mul_comm (B.coeff i _ k),mul_comm (B.coeff _ j k)]
  exact (B.coeff_assoc i l j k).symm

theorem left_product (i j : I) : B.left i * B.left j = ∑ s, B.coeff i j s • B.left s := by
  ext k l
  simp only [Matrix.mul_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,left_apply,
    mul_comm (B.coeff i _ k)]
  exact (B.coeff_assoc i j l k).symm

theorem exists_pos_coeff (i j : I) : ∃ k, 0 < B.coeff i j k := by
  by_contra! h
  have hz (k : I) : B.coeff i j k = 0 := le_antisymm (h k) (B.coeff_nonneg i j k)
  have eq := B.coeff_assoc (B.dual i) i j j
  simp only [hz,zero_mul,sum_const_zero] at eq
  have hle := single_le_sum (f := fun s => B.coeff (B.dual i) i s * B.coeff s j j)
    (fun s _ => mul_nonneg (B.coeff_nonneg _ _ _) (B.coeff_nonneg _ _ _)) (mem_univ B.unit)
  norm_num [eq,B.coeff_unit,B.coeff_one] at hle

/-- Right multiplication by the vector of coefficients `w`. -/
def rightSum (w : I → ℝ) : Matrix I I ℝ := ∑ i, w i • B.right i

theorem left_rightSum (i : I) (w : I → ℝ) :
    B.left i * B.rightSum w = B.rightSum w * B.left i := by
  simp only [rightSum,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,B.left_right]


theorem coeff_rotate (i j k : I) :
    B.coeff i j (B.dual k) = B.coeff j k (B.dual i) := by
  apply Complex.ofReal_injective
  rw [← B.coeff_eq,← B.coeff_eq,← B.trace_coeff,← B.trace_coeff,
    B.star_basis,B.star_basis,B.dual_dual,B.dual_dual,B.trace_comm (b k),mul_assoc]

variable [StarModule ℂ A]

theorem coeff_frobenius_right (i j k : I) : B.coeff i j k = B.coeff k (B.dual j) i := by
  rw [← B.dual_dual k,B.coeff_rotate,B.coeff_frobenius,
    B.coeff_rotate,B.dual_dual,B.dual_dual,← B.dual_dual j,B.coeff_rotate,B.dual_dual,B.dual_dual]

theorem coeff_dual (i j k : I) :
    B.coeff i j k = B.coeff (B.dual j) (B.dual i) (B.dual k) := by
  rw [B.coeff_frobenius_right,B.coeff_frobenius,B.coeff_frobenius_right]

theorem left_dual (i : I) : B.left (B.dual i) = (B.left i)ᵀ := by
  ext j k
  exact (B.coeff_frobenius i j k).symm

theorem rightSum_pos {w : I → ℝ} (hw : ∀ i, 0 < w i) (k j : I) :
    0 < B.rightSum w k j := by
  simp only [rightSum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,right_apply]
  obtain ⟨i,hi⟩ := B.exists_pos_coeff (B.dual j) k
  exact sum_pos' (fun s _ => mul_nonneg (hw s).le (B.coeff_nonneg _ _ _))
    ⟨i,mem_univ _,mul_pos (hw i) ((B.coeff_frobenius j i k).symm ▸ hi)⟩

end CatLib.FusionAlgebraBasis
