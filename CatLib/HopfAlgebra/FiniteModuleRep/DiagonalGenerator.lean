/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:29:04 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalAction

/-! # The generator of the induced diagonal module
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
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "l₀" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "δ₀" => Bialgebra.comulAlgHom k H
local notation "U" => restrict k (δ₀)
local notation "S" => antipode k (A := H)
local notation "F₀" => induce k H
variable (X : FiniteModuleRep k H)

theorem induce_gen (a : H) (x : X.V) :
    (F₀ X).ρ ((l₀) a) ((1 : H) ⊗ₜ[k] x) = a ⊗ₜ[k] x := by
  rw [induce_first, leftAction_tmul, mul_one]

theorem eval_mul_left (x : X.V) (a : H) (z : B) :
    TensorProduct.map LinearMap.id (X.eval x) ((l₀) a * z) =
      leftAction k H X a (TensorProduct.map LinearMap.id (X.eval x) z) := by
  induction z with
  | add v w hv hw => rw [mul_add, map_add, map_add, hv, hw, map_add]
  | tmul v w =>
    change TensorProduct.map LinearMap.id (X.eval x) ((a ⊗ₜ[k] (1 : H)) * _) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.id_apply, leftAction_tmul]

theorem induce_mixed (a b : H) (x : X.V) :
    (F₀ X).ρ (a ⊗ₜ[k] b) ((1 : H) ⊗ₜ[k] x) =
      TensorProduct.map LinearMap.id (X.eval x)
        ((l₀) a * TensorProduct.map (S) LinearMap.id (comul (R := k) b)) := by
  let r := ℛ k b
  rw [induce_tmul k H X a b _ x r, ← r.eq, map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul_left, TensorProduct.map_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, LinearMap.id_apply, leftAction_tmul, mul_one]
  rfl

/-- The map `x ↦ 1 ⊗ x` intertwines the action along the coproduct. -/
theorem induce_comul (a : H) (x : X.V) :
    (F₀ X).ρ (comul (R := k) a) ((1 : H) ⊗ₜ[k] x) = (1 : H) ⊗ₜ[k] X.ρ a x := by
  let r := ℛ k a
  rw [← r.eq, map_sum, LinearMap.sum_apply]
  simp only [induce_mixed]
  have h := congrArg (TensorProduct.map (LinearMap.id : H →ₗ[k] H) (X.eval x)) (recover k H a r)
  rw [map_sum] at h
  exact h

/-- Component of the unit of the induction adjunction. -/
def generator : X ⟶ (U).obj (F₀ X) where
  hom := ModuleCat.ofHom (TensorProduct.mk k H X.V (1 : H))
  comm a x := (induce_comul k H X a x).symm

end Diagonal

end CatLib.FiniteModuleRep
