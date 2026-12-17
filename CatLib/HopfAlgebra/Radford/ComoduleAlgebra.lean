/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:58:15 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.LeftCoaction
public import CatLib.HopfAlgebra.Radford.ModuleAlgebra

/-! # The coinvariants form a left comodule algebra (EGNO 8.25.3) -/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false

variable {k A K : Type*} [Field k] [Ring A] [Bialgebra k A]
    [Ring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)
local notation "B" => rangeAlgebra i π split
local notation "p" => projection i π
local notation "q" => LinearMap.rangeRestrict (projection i π)
local notation "j" => Subalgebra.val (rangeAlgebra i π split)

/-- The left coaction with its codomain written using the subalgebra structure. -/
def algebraCoaction : B →ₗ[k] K ⊗[k] B := projectedCoaction i π

/-- The ordinary ambient left coaction of K on A. -/
def ambientLeftCoaction : A →ₐ[k] K ⊗[k] A :=
  (Algebra.TensorProduct.map π.toAlgHom (AlgHom.id k A)).comp (Bialgebra.comulAlgHom k A)

/-- Inclusion recovers the ambient left coaction. -/
theorem include_projectedCoaction (b : B) :
    Algebra.TensorProduct.map (AlgHom.id k K) (j) (algebraCoaction i π split b) =
      ambientLeftCoaction π b.val := by
  have nat (t : A ⊗[k] A) :
      Algebra.TensorProduct.map (AlgHom.id k K) (j) (TensorProduct.map π.toLinearMap (q) t) =
        TensorProduct.map π.toLinearMap LinearMap.id ((p).lTensor A t) := by
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  exact (nat (comul b.val)).trans (by rw [coinvariants_leftCoideal i π split]; rfl)

/-- Inclusion remains injective after tensoring with K. -/
theorem include_injective : Function.Injective (Algebra.TensorProduct.map (AlgHom.id k K) (j)) := by
  refine Function.LeftInverse.injective (g := (q).lTensor K) ?_
  intro t
  induction t with
  | tmul h b => exact congrArg (h ⊗ₜ[k] ·) (project_coinvariant i π split b)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The left coaction on B preserves the algebra unit. -/
theorem projectedCoaction_one : algebraCoaction i π split (1 : B) = (1 : K ⊗[k] B) := by
  apply include_injective i π split
  rw [include_projectedCoaction i π split, map_one]
  exact map_one _

/-- The left coaction on B preserves multiplication. -/
theorem projectedCoaction_mul (b c : B) :
    algebraCoaction i π split (b * c) = algebraCoaction i π split b * algebraCoaction i π split c := by
  apply include_injective i π split
  let f := Algebra.TensorProduct.map (AlgHom.id k K) (j)
  calc
    f _ = ambientLeftCoaction π (b.val * c.val) := include_projectedCoaction i π split (b * c)
    _ = ambientLeftCoaction π b.val * ambientLeftCoaction π c.val := map_mul _ _ _
    _ = f (algebraCoaction i π split b) * f (algebraCoaction i π split c) :=
      congrArg₂ (· * ·) (include_projectedCoaction i π split b).symm (include_projectedCoaction i π split c).symm
    _ = _ := (map_mul f _ _).symm

end CatLib.RadfordBiproduct

