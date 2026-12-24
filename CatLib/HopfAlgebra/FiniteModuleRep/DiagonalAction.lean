/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:27:48 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalConvolution
public import CatLib.HopfAlgebra.TensorAntipode

/-! # The induced action for restriction along the coproduct (FGS §5.5)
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
local notation "C" => FiniteModuleRep k H
local notation "L" => regular k H
namespace Diagonal
local notation "B" => H ⊗[k] H
local notation "T" => FiniteModuleRep k (B)
local notation "l₀" => (Algebra.TensorProduct.includeLeft : H →ₐ[k] B)
local notation "r₀" => (Algebra.TensorProduct.includeRight : H →ₐ[k] B)
local notation "S" => antipode k (A := H)
variable (X : FiniteModuleRep k H)

/-- The left action by right multiplication through the antipode. -/
def rightRegular : C where
  V := ModuleCat.of k H
  finite := inferInstanceAs (FiniteDimensional k H)
  ρ := AlgHom.ofLinearMap ((LinearMap.mul k H).flip ∘ₗ (S))
    (by
      apply LinearMap.ext
      intro x
      change x * antipode k (1 : H) = x
      rw [antipode_one, mul_one])
    (by
      intro a b
      apply LinearMap.ext
      intro x
      change x * antipode k (a*b) = x * antipode k b * antipode k a
      rw [antipode_mul_antidistrib, mul_assoc])

local notation "L₀" => rightRegular k H
local notation "RR" => fun X => tensor (L₀) X

def leftAction : H →ₐ[k] Module.End k (H ⊗[k] X.V) :=
  ((L).tensorAction X).comp (l₀)

theorem leftAction_tmul (a h : H) (x : X.V) :
    leftAction k H X a (h ⊗ₜ[k] x) = (a*h) ⊗ₜ[k] x := by
  change (L).tensorAction X (a ⊗ₜ[k] 1) _ = _
  rw [tensorAction_tmul, map_one]
  rfl

theorem second_tmul (b h : H) (x : X.V) {ι : Type*} (r : Repr k b ι) :
    (RR X).ρ b (h ⊗ₜ[k] x) =
      ∑ i ∈ r.index, (h * antipode k (r.left i)) ⊗ₜ[k] X.ρ (r.right i) x := by
  rw [tensor_ρ_apply_tmul, ← r.eq, map_sum]
  exact Finset.sum_congr rfl fun _ _ => rfl

theorem commute (a b : H) : Commute (leftAction k H X a) ((RR X).ρ b) := by
  apply TensorProduct.ext'
  intro h x
  change leftAction k H X a ((RR X).ρ b (h ⊗ₜ[k] x)) =
    (RR X).ρ b (leftAction k H X a (h ⊗ₜ[k] x))
  rw [leftAction_tmul, second_tmul k H X b h x (ℛ k b),
    second_tmul k H X b _ x (ℛ k b), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [leftAction_tmul, mul_assoc]

/-- Induction on objects. The second copy acts by the right antipode
on the regular factor and by the given representation on the input. -/
def induce : T where
  V := (RR X).V
  finite := (RR X).finite
  ρ := Algebra.TensorProduct.lift (leftAction k H X) (RR X).ρ (commute k H X)

theorem induce_first (a : H) (z : H ⊗[k] X.V) :
    (induce k H X).ρ ((l₀) a) z = leftAction k H X a z := by
  change (Algebra.TensorProduct.lift _ _ (commute k H X)) (a ⊗ₜ[k] 1) z = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]

theorem induce_second (b : H) (z : H ⊗[k] X.V) :
    (induce k H X).ρ ((r₀) b) z = (RR X).ρ b z := by
  change (Algebra.TensorProduct.lift _ _ (commute k H X)) (1 ⊗ₜ[k] b) z = _
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  rfl

/-- The formula `(a ⊗ b) • (h ⊗ x) = ∑ a h S(b₁) ⊗ b₂ x`. -/
theorem induce_tmul (a b h : H) (x : X.V) {ι : Type*} (r : Repr k b ι) :
    (induce k H X).ρ (a ⊗ₜ[k] b) (h ⊗ₜ[k] x) =
      ∑ i ∈ r.index, (a * h * antipode k (r.left i)) ⊗ₜ[k] X.ρ (r.right i) x := by
  change (Algebra.TensorProduct.lift _ _ (commute k H X)) (a ⊗ₜ[k] b) (h ⊗ₜ[k] x) = _
  rw [Algebra.TensorProduct.lift_tmul, Module.End.mul_apply]
  refine (congrArg (leftAction k H X a) (second_tmul k H X b h x r)).trans ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [leftAction_tmul, mul_assoc]

end Diagonal

end CatLib.FiniteModuleRep
