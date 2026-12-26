/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:15:38 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.Psi
public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalConjugation
public import CatLib.HopfAlgebra.FiniteModuleRep.FixedCentralizer
public import Mathlib.Algebra.Category.AlgCat.Basic

/-! # Iterated diagonal and the algebra of tensor coordinates
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

open FiniteModuleRep Coalgebra WithConv QuantumDouble HopfAlgebra
open scoped RingTheory.LinearMap
open HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid finiteReverseDual
open YetterDrinfeld
local notation "t" => identityTest k H
local notation "J₀" => FiniteModuleRep.unit k H
local notation "M" => ModuleCat.of k k
local notation "A₀" => fun n => adjointPower k H n (J₀)

/-- The right-associated tensor powers of an algebra, with scalar
coefficient at the right. -/
def powerAlgebra : ℕ → AlgCat.{u} k
  | 0 => AlgCat.of k k
  | n+1 => AlgCat.of k (H ⊗[k] powerAlgebra n)

local notation "B" => powerAlgebra k H

/-- Underlying vector spaces of the tensor powers. -/
def powerCoordinates : (n : ℕ) → tensorPower H n (M) ≃ₗ[k] B n
  | 0 => LinearEquiv.refl k k
  | n+1 => TensorProduct.congr (LinearEquiv.refl k H) (powerCoordinates n)

/-- The iterated coproduct, starting with the counit in degree zero. -/
def diagonal : (n : ℕ) → H →ₐ[k] B n
  | 0 => Bialgebra.counitAlgHom k H
  | n+1 => IsConjugation.tensorDiagonal k H (diagonal n)

omit [FiniteDimensional k H] in
theorem diagonal_succ (n : ℕ) (b : H) {ι : Type*} (r : Repr k b ι) :
    diagonal k H (n+1) b = ∑ i ∈ r.index,
      (show B (n+1) from r.left i ⊗ₜ[k] diagonal k H n (r.right i)) := by
  change Algebra.TensorProduct.map (AlgHom.id k H) (diagonal k H n) (comul b) = _
  rw [← r.eq, map_sum]
  exact Finset.sum_congr rfl fun i _ => Algebra.TensorProduct.map_tmul _ _ _ _

/-- The same tensor powers, identified with the iterated adjoint module. -/
def adjointCoordinates (n : ℕ) : (A₀ n).V ≃ₗ[k] B n :=
  ((t).coordinates n (J₀)).trans (powerCoordinates k H n)

theorem adjointCoordinates_succ (n : ℕ) :
    adjointCoordinates k H (n+1) =
      TensorProduct.congr (LinearEquiv.refl k H) (adjointCoordinates k H n) := by
  apply LinearEquiv.ext
  intro z
  change H ⊗[k] (A₀ n).V at z
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    change TensorProduct.congr (LinearEquiv.refl k H) (powerCoordinates k H n)
      (TensorProduct.congr (LinearEquiv.refl k H) ((t).coordinates n (J₀)) (x ⊗ₜ[k] y)) = _
    simp only [TensorProduct.congr_tmul]
    rfl

theorem adjoint_conjugation (n : ℕ) :
    IsConjugation k H (A₀ n) (adjointCoordinates k H n) (diagonal k H n) := by
  induction n with
  | zero => exact IsConjugation.counit k H
  | succ n ih =>
    rw [adjointCoordinates_succ]
    exact ih.step

end CatLib.DavydovYetter.Hopf
