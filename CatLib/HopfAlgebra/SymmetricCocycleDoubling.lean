/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:06:09 +08:00
-/
module

public import CatLib.HopfAlgebra.SymmetricCocycleEvaluation

/-! # Doubling modulo coboundaries for polynomial two-cocycles -/

@[expose] public section
noncomputable section
namespace SymmetricAlgebra.Cocycle

open Coalgebra TensorProduct
open scoped TensorProduct

variable (k V : Type*) [Field k] [AddCommGroup V] [Module k V]
local notation "S" => SymmetricAlgebra k V

/-- The universal first point `x` in `S(V) ⊗ S(V)`. -/
def left : V →ₗ[k] S ⊗[k] S :=
  Algebra.TensorProduct.includeLeft.toLinearMap.comp (ι k V)

/-- The universal second point `y` in `S(V) ⊗ S(V)`. -/
def right : V →ₗ[k] S ⊗[k] S :=
  Algebra.TensorProduct.includeRight.toLinearMap.comp (ι k V)

theorem lift_left (a : S) : lift (left k V) a = a ⊗ₜ[k] (1 : S) := by
  have h : lift (left k V) = Algebra.TensorProduct.includeLeft := by
    ext v
    exact lift_ι_apply (left k V) v
  exact DFunLike.congr_fun h a

theorem lift_right (a : S) : lift (right k V) a = (1 : S) ⊗ₜ[k] a := by
  have h : lift (right k V) = Algebra.TensorProduct.includeRight := by
    ext v
    exact lift_ι_apply (right k V) v
  exact DFunLike.congr_fun h a

theorem eval₂_left_right (u : S ⊗[k] S) : eval₂ (left k V) (right k V) u = u := by
  induction u using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, h, h']
  | tmul a b =>
    rw [eval₂_tmul, lift_left, lift_right, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem lift_left_add_right (a : S) : lift (left k V + right k V) a = comul (R := k) a := by
  rw [← eval₂_comul, eval₂_left_right]

/-- Reduced comultiplication, the coboundary with the sign in EGNO (5.17). -/
def coboundary : S →ₗ[k] S ⊗[k] S :=
  comul - (TensorProduct.mk k S S).flip 1 - TensorProduct.mk k S S 1

theorem coboundary_apply (a : S) :
    coboundary k V a = comul (R := k) a - a ⊗ₜ[k] (1 : S) - (1 : S) ⊗ₜ[k] a := rfl

/-- Simultaneously substitute `2x, 2y`. -/
def double : S ⊗[k] S →ₐ[k] S ⊗[k] S :=
  eval₂ (left k V + left k V) (right k V + right k V)

private theorem eval_diagonal (x : V →ₗ[k] S ⊗[k] S) (u : S ⊗[k] S) :
    eval₂ x x u = lift x (LinearMap.mul' k S u) := by
  induction u using TensorProduct.inductionOn with
  | add _ _ h h' => rw [map_add, map_add, map_add, h, h']
  | tmul a b => rw [eval₂_tmul, LinearMap.mul'_apply, map_mul]

/-- On a symmetric cocycle, simultaneous doubling is twice the identity
modulo a specific coboundary, given by restriction to the diagonal. -/
theorem double_sub_two {u : S ⊗[k] S}
    (hs : TensorProduct.comm k S S u = u) (h : IsCocycle u) :
    double k V u - (2 : k) • u = coboundary k V (LinearMap.mul' k S u) := by
  have t := h.doubling hs (left k V) (right k V)
  rw [eval₂_left_right, eval_diagonal, eval_diagonal, eval_diagonal,
    lift_left_add_right, lift_left, lift_right] at t
  rw [two_smul]
  exact t

theorem lift_double (x : V →ₗ[k] S ⊗[k] S) (a : S) :
    lift (x + x) a = lift x (lift (ι k V + ι k V) a) := by
  have h : lift (x + x) = (lift x).comp (lift (ι k V + ι k V)) := by
    ext v
    simp
  exact DFunLike.congr_fun h a

/-- Simultaneous doubling preserves the subspace of coboundaries. -/
theorem double_coboundary (a : S) :
    double k V (coboundary k V a) = coboundary k V (lift (ι k V + ι k V) a) := by
  rw [double, coboundary_apply, map_sub, map_sub, eval₂_comul, eval₂_tmul, eval₂_tmul,
    map_one, map_one, mul_one, one_mul, add_add_add_comm, lift_double, lift_double, lift_double,
    lift_left_add_right, lift_left, lift_right, coboundary_apply]

end SymmetricAlgebra.Cocycle
