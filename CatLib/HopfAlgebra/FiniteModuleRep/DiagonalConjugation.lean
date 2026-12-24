/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:14:20 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.TensorConjugation

/-! # Conjugation along an iterated coproduct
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
variable {A : Type u} [Ring A] [Algebra k A]
  (W : FiniteModuleRep k H) (e : W.V ≃ₗ[k] A) (D : H →ₐ[k] A)
namespace IsConjugation
local notation "B" => H ⊗[k] A
local notation "left" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "right" => (Algebra.TensorProduct.includeRight : A →ₐ[k] B)
local notation "l₀" => toConv (AlgHom.toLinearMap (left))
local notation "r₀" => toConv (AlgHom.toLinearMap (AlgHom.comp (right) D))
local notation "ad" => FiniteModuleRep.adjoint k H W
local notation "E" => TensorProduct.congr (LinearEquiv.refl k H) e

omit [FiniteDimensional k H] in
theorem counit :
    IsConjugation k H (FiniteModuleRep.unit k H) (LinearEquiv.refl k k)
      (Bialgebra.counitAlgHom k H) := by
  intro x
  change _ * (1 : WithConv (H →ₗ[k] k)) = _
  rw [mul_one]
  rfl

variable {k H W e D} (h : IsConjugation k H W e D)
include h

omit [FiniteDimensional k H] in
theorem second (x : H) (w : W.V) :
    toConv (TensorProduct.mk k H A x ∘ₗ e.toLinearMap ∘ₗ W.eval w) * r₀ =
      toConv (TensorProduct.mk k H A x ∘ₗ LinearMap.mulRight k (e w) ∘ₗ D.toLinearMap) := by
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  let r := ℛ k b
  refine (r.convMul_apply _ _).trans ?_
  change _ = x ⊗ₜ[k] (D b * e w)
  rw [← h.sum w b r, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (x ⊗ₜ[k] e (W.ρ (r.left i) w)) * ((1 : H) ⊗ₜ[k] D (r.right i)) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

theorem pure (x : H) (w : W.V) :
    toConv ((E).toLinearMap ∘ₗ (ad).eval (x ⊗ₜ[k] w)) *
      toConv (tensorDiagonal k H D).toLinearMap =
      toConv (LinearMap.mulRight k ((E) (x ⊗ₜ[k] w)) ∘ₗ
        (tensorDiagonal k H D).toLinearMap) := by
  rw [tensorDiagonal_conv, ← mul_assoc, cancel_left, diagonal_tmul, mul_assoc, h.second]
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  let r := ℛ k b
  refine (r.convMul_apply _ _).trans ?_
  change _ = Algebra.TensorProduct.map (AlgHom.id k H) D (comul b) * (E) (x ⊗ₜ[k] w)
  rw [← r.eq, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((r.left i) ⊗ₜ[k] (1 : A)) * (x ⊗ₜ[k] (D (r.right i) * e w)) = _
  simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- Extension by the adjoint action in the first tensor slot. -/
theorem step : IsConjugation k H (ad) (E) (tensorDiagonal k H D) := by
  intro z
  apply WithConv.ext
  apply LinearMap.ext
  intro b
  let r := ℛ k b
  let d := tensorDiagonal k H D
  have eq (v : H ⊗[k] W.V) :
      ∑ i ∈ r.index, (E) ((ad).ρ (r.left i) v) * d (r.right i) = d b * (E) v := by
    induction v with
    | tmul x w =>
      refine (r.convMul_apply (toConv ((E).toLinearMap ∘ₗ (ad).eval (x ⊗ₜ[k] w)))
        (toConv d.toLinearMap)).symm.trans ?_
      exact congrArg (fun p : WithConv (H →ₗ[k] B) => p b) (h.pure x w)
    | add x y hx hy => simp only [map_add, add_mul, mul_add, Finset.sum_add_distrib, hx, hy]
  exact (r.convMul_apply _ _).trans (eq z)

end IsConjugation

end CatLib.FiniteModuleRep
