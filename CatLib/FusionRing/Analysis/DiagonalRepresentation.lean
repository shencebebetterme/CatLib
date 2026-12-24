/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:17:28 +08:00
-/
module

public import CatLib.FusionRing.Analysis.PositiveYoung

/-! # A representation criterion for positivity of the diagonal

The mixed matrix coefficients on pairs of pure tensors suffice.
Extending in both tensor variables tests positivity on arbitrary
vectors of the tensor product.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder TensorProduct
open TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A V : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [AddCommGroup V] [Module ℂ V] (P : FusionBialgebra I A)
    (T : A →ₐ[ℂ] Module.End ℂ V) (q : V → V →ₗ[ℂ] ℂ) (L : A ⊗[ℂ] A →ₗ[ℂ] V)
    (add : ∀ a b c, q (a+b) c = q a c + q b c)
    (coeff : ∀ i x y z w, q (L (x ⊗ₜ[ℂ] y)) (T (P.atom i) (L (z ⊗ₜ[ℂ] w))) =
      P.trace (star x * P.atom i * z) * P.trace (star y * P.atom i * w) / (P.weight i : ℂ))
local notation "t" => P.trace
local notation "τ" => tensorTrace P.trace P.trace
include add coeff

theorem diagonal_coefficient (i : I) (v w : A ⊗[ℂ] A) :
    q (L v) (T (P.atom i) (L w)) = τ (star v * P.diagonal (P.atom i) * w) := by
  induction v using TensorProduct.inductionOn with
  | tmul a b =>
    induction w using TensorProduct.inductionOn with
    | tmul c d =>
      rw [coeff,P.diagonal_atom,mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,
        star_tmul,Algebra.TensorProduct.tmul_mul_tmul,Algebra.TensorProduct.tmul_mul_tmul,
        tensorTrace_tmul,div_eq_mul_inv,mul_comm]
    | add v w h k =>
      rw [map_add,map_add,map_add,h,k,mul_add,map_add]
  | add x y h k =>
    rw [map_add,add,h,k,star_add,add_mul,add_mul,map_add]

theorem diagonal_compression (x : A) (v w : A ⊗[ℂ] A) :
    q (L v) (T x (L w)) = τ (star v * P.diagonal x * w) := by
  rw [← P.atomBasis.sum_repr x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,
    Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,P.atomBasis_apply,
    P.diagonal_coefficient T q L add coeff]

theorem positiveDiagonal_of_representation (pos : ∀ x v, 0 ≤ q v (T (star x*x) v)) :
    P.PositiveDiagonal := by
  let : FiniteDimensional ℂ A := Module.Finite.equiv P.fourier
  intro x
  apply ((P.trace_positive.tensor P.trace_positive).square_iff
    (by rw [← P.diagonal_star,star_mul,star_star])).mpr
  intro v
  rw [← P.diagonal_compression T q L add coeff]
  exact pos x _

end CatLib.FusionBialgebra
