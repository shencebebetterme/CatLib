/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:01:15 +08:00
-/
module

public import CatLib.FusionRing.Analysis.PositiveYoung

/-! # The diagonal as adjoint of dual convolution

The full tensor product tests positivity of the diagonal. In
particular it suffices to evaluate the dual convolution of a tensor
square against a positive vector functional on the Fourier algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open TensorProduct Finset
open scoped Classical ComplexOrder TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)
local notation "t" => P.trace
local notation "τ" => tensorTrace P.trace P.trace

/-- Linearization of convolution on the dual. -/
def tensorProductMap : A ⊗[ℂ] A →ₗ[ℂ] A := TensorProduct.lift P.dualProduct

theorem tensorProductMap_tmul (x y : A) :
    P.tensorProductMap (x ⊗ₜ[ℂ] y) = P.dualConvolution x y := rfl

theorem trace_atom_mul (i : I) (x : A) :
    t (P.atom i * x) = P.fourier.symm x (P.dual i) * (P.weight i : ℂ) := by
  rw [P.trace_positive.1,← star_star x,P.trace_atom,P.inverse_star,star_star,star_star]

theorem diagonal_atom_pair (i : I) (x y : A) :
    τ (P.diagonal (P.atom i) * (x ⊗ₜ[ℂ] y)) = t (P.atom i * P.dualConvolution x y) := by
  rw [P.diagonal_atom,smul_mul_assoc,Algebra.TensorProduct.tmul_mul_tmul,map_smul,
    smul_eq_mul,tensorTrace_tmul,P.trace_atom_mul,P.trace_atom_mul,P.trace_atom_mul,
    dualConvolution,LinearEquiv.symm_apply_apply,Pi.mul_apply]
  have h := P.weight_ne_zero i
  field_simp

theorem diagonal_adjoint (z : A) (v : A ⊗[ℂ] A) :
    τ (P.diagonal z * v) = t (z * P.tensorProductMap v) := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    rw [← P.atomBasis.sum_repr z,P.tensorProductMap_tmul]
    simp only [map_sum,map_smul,sum_mul,smul_mul_assoc,P.atomBasis_apply,P.diagonal_atom_pair]
  | add u v h k => rw [mul_add,map_add,h,k,map_add,mul_add,map_add]

theorem positiveDiagonal_of_compression
    (h : ∀ (a : A) (v : A ⊗[ℂ] A), 0 ≤ t (a * P.tensorProductMap (v * star v) * star a)) :
    P.PositiveDiagonal := by
  let : FiniteDimensional ℂ A := Module.Finite.equiv P.fourier
  intro a
  apply ((P.trace_positive.tensor P.trace_positive).square_iff
    (by rw [← P.diagonal_star,star_mul,star_star])).mpr
  intro v
  rw [mul_assoc,(P.trace_positive.tensor P.trace_positive).1,mul_assoc,P.diagonal_adjoint,
    mul_assoc,P.trace_positive.1]
  exact h a v

end CatLib.FusionBialgebra
