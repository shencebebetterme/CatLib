/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:13:29 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Conjugation

/-! # Convolution identities for adjoining a regular factor
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
open Coalgebra WithConv HopfAlgebra YetterDrinfeld
open scoped RingTheory.LinearMap ModuleCat
local notation "L" => regular k H
local notation "R₀" => rightMul k H
variable {A : Type u} [Ring A] [Algebra k A]
  (W : FiniteModuleRep k H) (e : W.V ≃ₗ[k] A) (D : H →ₐ[k] A)
namespace IsConjugation
local notation "B" => H ⊗[k] A
local notation "left" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "right" => (Algebra.TensorProduct.includeRight : A →ₐ[k] B)
local notation "l₀" => toConv (AlgHom.toLinearMap (left))
local notation "r₀" => toConv (AlgHom.toLinearMap (AlgHom.comp (right) D))
local notation "ad" => FiniteModuleRep.adjoint k H W
local notation "diag" => tensor (L) W
local notation "E" => TensorProduct.congr (LinearEquiv.refl k H) e

/-- Add a tensorand to an iterated diagonal. -/
def tensorDiagonal : H →ₐ[k] B :=
  (Algebra.TensorProduct.map (AlgHom.id k H) D).comp (Bialgebra.comulAlgHom k H)

omit [FiniteDimensional k H] in
theorem tensorDiagonal_conv :
    toConv (tensorDiagonal k H D).toLinearMap = l₀ * r₀ := by
  apply WithConv.ext
  change (TensorProduct.map (LinearMap.id : H →ₗ[k] H) D.toLinearMap) ∘ₗ comul =
    LinearMap.mul' k _ ∘ₗ TensorProduct.map (left).toLinearMap ((right).comp D).toLinearMap ∘ₗ _
  rw [← LinearMap.comp_assoc]
  congr 1
  ext x y
  simp [Algebra.TensorProduct.tmul_mul_tmul]

omit [FiniteDimensional k H] in
theorem map_right (z : H ⊗[k] W.V) (h : H) :
    (E) (R₀ W.V h z) = (E) z * (left) h := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy, add_mul]
  | tmul x y => simp [rightMul_apply, Algebra.TensorProduct.tmul_mul_tmul]

/-- Multiplication by the first copy of the identity cancels the
antipode in the adjoint action. -/
theorem cancel_left (z : H ⊗[k] W.V) :
    toConv ((E).toLinearMap ∘ₗ (ad).eval z) * l₀ =
      toConv ((E).toLinearMap ∘ₗ (diag).eval z) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  let r := ℛ k b
  refine (r.convMul_apply _ _).trans ?_
  have h := congrArg (E) (adjoint_comm k H W (ad) (𝟙 _) z b r)
  rw [map_sum] at h
  simp only [map_right] at h
  exact h

/-- The diagonal tensor action acts separately on a pure tensor. -/
theorem diagonal_tmul (x : H) (w : W.V) :
    toConv ((E).toLinearMap ∘ₗ (diag).eval (x ⊗ₜ[k] w)) =
      l₀ * toConv ((TensorProduct.mk k H A x) ∘ₗ e.toLinearMap ∘ₗ W.eval w) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  let r := ℛ k b
  refine Eq.trans ?_ (r.convMul_apply _ _).symm
  change (E) ((diag).ρ b (x ⊗ₜ[k] w)) = _
  rw [tensor_ρ_apply_tmul, ← r.eq, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (E) ((r.left i * x) ⊗ₜ[k] W.ρ (r.right i) w) =
    (r.left i ⊗ₜ[k] (1 : A)) * (x ⊗ₜ[k] e (W.ρ (r.right i) w))
  simp [Algebra.TensorProduct.tmul_mul_tmul]

end IsConjugation

end CatLib.FiniteModuleRep
