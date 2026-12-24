/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:09:35 +08:00
-/
module

public import CatLib.LinearAlgebra.TensorSchatten
public import CatLib.FusionRing.Analysis.PositiveDiagonal
public import CatLib.FusionRing.Analysis.FourierInterpolation

/-! # The diagonal norm criterion for dual Young

Liu–Palcoux–Wu, Proposition 5.5. The coefficient on the second
leg is paired with the contragredient. The tensor trace formula,
Hölder and multiplicativity of tensor trace norms give the full
Young triangle with the same constant.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open Finset TensorProduct
open scoped Classical ComplexOrder TensorProduct
set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] IsPositiveTrace.schatten
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)
local notation "t" => P.trace
local notation "s" => P.trace_positive.schatten

theorem diagonal_one : P.diagonal 1 = 1 := by
  have e := P.diagonal_atom P.unit
  rwa [P.atom_unit,P.weight_unit,Complex.ofReal_one,inv_one,one_smul,
    ← Algebra.TensorProduct.one_def] at e

theorem trace_contragredient_atom (x : A) (i : I) :
    t (P.atom i * P.contragredient x) = P.fourier.symm x i * (P.weight i : ℂ) := by
  rw [P.trace_positive.1,P.contragredient_apply,P.conjugate_star,P.trace_atom,conjugate,
    LinearEquiv.symm_apply_apply,Pi.star_apply,star_star]

theorem diagonal_pair (x y z : A) :
    tensorTrace t t (P.diagonal x * (z ⊗ₜ[ℂ] P.contragredient y)) =
      t (P.dualConvolution x y * z) := by
  rw [P.dualConvolution_sum]
  simp only [diagonal,LinearMap.coe_mk,AddHom.coe_mk,sum_mul,smul_mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul,map_sum,map_smul,tensorTrace_tmul,
    P.trace_contragredient_atom,smul_eq_mul]
  exact sum_congr rfl fun i _ => by ring

variable [FiniteDimensional ℂ A]

def DiagonalBound (K : ℝ) : Prop :=
  ∀ x, (P.trace_positive.tensor P.trace_positive).schatten 0 (P.diagonal x) ≤ K * s 0 x

theorem dualInfinity_of_diagonal {K : ℝ} (hk : 0 ≤ K) (h : P.DiagonalBound K) :
    P.DualInfinity K := by
  intro x y
  apply P.trace_positive.schatten_le_mul (by simp) (mul_nonneg hk
    (mul_nonneg (P.trace_positive.schatten_nonneg _ _) (P.trace_positive.schatten_nonneg _ _)))
  intro z hz
  rw [sub_zero] at hz
  rw [P.dualConvolution_comm,← P.diagonal_pair]
  have l := (P.trace_positive.tensor P.trace_positive).holder_mul (a := 0)
    (by simp) (P.diagonal y) (z ⊗ₜ[ℂ] P.contragredient x)
  rw [sub_zero,P.trace_positive.schatten_tmul P.trace_positive (by simp),
    P.contragredient_apply,P.conjugate_norm (by simp),P.trace_positive.schatten_star (by simp)] at l
  refine l.trans ((mul_le_mul (h y)
    (mul_le_of_le_one_left (P.trace_positive.schatten_nonneg _ _) hz)
    (mul_nonneg (P.trace_positive.schatten_nonneg _ _) (P.trace_positive.schatten_nonneg _ _))
    (mul_nonneg hk (P.trace_positive.schatten_nonneg _ _))).trans_eq ?_)
  ring

theorem dualYoung_of_diagonal (h : P.DiagonalBound 1) : P.DualYoung :=
  P.dualYoung_of_one ((P.dual_one_iff_infty zero_le_one).mpr
    (P.dualInfinity_of_diagonal zero_le_one h))

end CatLib.FusionBialgebra
