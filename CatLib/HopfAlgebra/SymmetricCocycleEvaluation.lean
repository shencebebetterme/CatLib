/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:05:01 +08:00
-/
module

public import CatLib.HopfAlgebra.Primitive.Symmetric

/-! # Evaluating the cocycle identity in a symmetric algebra

We use points valued in any commutative algebra. In particular the two
universal points recover the original tensor, even for infinite-dimensional
`V`. No polynomial identity principle or finite-dimensional reduction is needed.
-/

@[expose] public section
noncomputable section
namespace SymmetricAlgebra.Cocycle

open Coalgebra TensorProduct
open scoped TensorProduct

variable {k V R : Type*} [Field k] [AddCommGroup V] [Module k V]
  [CommRing R] [Algebra k R]

local notation "S" => SymmetricAlgebra k V

/-- Equation (5.18), with the two sides parenthesized on the right. -/
def IsCocycle (u : S ⊗[k] S) : Prop :=
  TensorProduct.assoc k S S S ((comul (R := k)).rTensor S u + u ⊗ₜ[k] (1 : S)) =
    (comul (R := k)).lTensor S u + (1 : S) ⊗ₜ[k] u

/-- Evaluate a polynomial in two sets of variables at two algebra-valued points. -/
def eval₂ (x y : V →ₗ[k] R) : S ⊗[k] S →ₐ[k] R :=
  Algebra.TensorProduct.lift (lift x) (lift y) (fun _ _ => Commute.all _ _)

@[simp] theorem eval₂_tmul (x y : V →ₗ[k] R) (a b : S) :
    eval₂ x y (a ⊗ₜ[k] b) = lift x a * lift y b := rfl

theorem eval₂_comul (x y : V →ₗ[k] R) (a : S) :
    eval₂ x y (comul (R := k) a) = lift (x + y) a := by
  have h : (eval₂ x y).comp (Bialgebra.comulAlgHom k S) = lift (x + y) := by
    ext v
    simp
  exact DFunLike.congr_fun h a

theorem eval₂_symm {u : S ⊗[k] S} (hs : TensorProduct.comm k S S u = u)
    (x y : V →ₗ[k] R) : eval₂ x y u = eval₂ y x u := by
  conv_rhs => rw [← hs]
  clear hs
  induction u using TensorProduct.inductionOn with
  | add _ _ h h' => simp only [map_add, h, h']
  | tmul a b => simp [mul_comm]

private def eval₃ (x y z : V →ₗ[k] R) : S ⊗[k] (S ⊗[k] S) →ₐ[k] R :=
  Algebra.TensorProduct.lift (lift x) (eval₂ y z) (fun _ _ => Commute.all _ _)

private theorem eval₃_tmul (x y z : V →ₗ[k] R) (a : S) (b : S ⊗[k] S) :
    eval₃ x y z (a ⊗ₜ[k] b) = lift x a * eval₂ y z b := rfl

private theorem eval₃_assoc (x y z : V →ₗ[k] R) (a : S ⊗[k] S) (b : S) :
    eval₃ x y z (TensorProduct.assoc k S S S (a ⊗ₜ[k] b)) = eval₂ x y a * lift z b := by
  induction a using TensorProduct.inductionOn with
  | add _ _ h h' => rw [add_tmul, map_add, map_add, h, h', map_add, add_mul]
  | tmul a b => rw [assoc_tmul, eval₃_tmul, eval₂_tmul, eval₂_tmul, mul_assoc]

/-- The tensor equation evaluated at `x,y,z` is the polynomial cocycle identity. -/
theorem IsCocycle.eval {u : S ⊗[k] S} (h : IsCocycle u) (x y z : V →ₗ[k] R) :
    eval₂ (x + y) z u + eval₂ x y u = eval₂ x (y + z) u + eval₂ y z u := by
  have hl : eval₃ x y z (TensorProduct.assoc k S S S ((comul (R := k)).rTensor S u)) =
      eval₂ (x + y) z u := by
    clear h
    induction u using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, h, h']
    | tmul a b => rw [LinearMap.rTensor_tmul, eval₃_assoc, eval₂_comul, eval₂_tmul]
  have hr : eval₃ x y z ((comul (R := k)).lTensor S u) = eval₂ x (y + z) u := by
    clear h hl
    induction u using TensorProduct.inductionOn with
    | add _ _ h h' => simp only [map_add, h, h']
    | tmul a b => rw [LinearMap.lTensor_tmul, eval₃_tmul, eval₂_comul, eval₂_tmul]
  simpa only [map_add, hl, hr, eval₃_assoc, eval₃_tmul, map_one, one_mul, mul_one] using
    congrArg (eval₃ x y z) h

/-- The abelian group calculation in EGNO 5.10.3. -/
theorem IsCocycle.doubling {u : S ⊗[k] S} (h : IsCocycle u)
    (hs : TensorProduct.comm k S S u = u) (x y : V →ₗ[k] R) :
    eval₂ (x + x) (y + y) u - (eval₂ x y u + eval₂ x y u) =
      eval₂ (x + y) (x + y) u - eval₂ x x u - eval₂ y y u := by
  have h₁ := h.eval x x (y + y)
  have h₂ := h.eval x y y
  have h₃ := h.eval x y (x + y)
  rw [add_left_comm y x y, eval₂_symm hs y (x + y)] at h₃
  rw [eq_sub_iff_add_eq.mpr h₁, eq_sub_iff_add_eq.mpr h₃, ← sub_eq_iff_eq_add.mpr h₂]
  abel

end SymmetricAlgebra.Cocycle
