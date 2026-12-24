/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 06:29:50 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.DiagonalGenerator

/-! # Extending maps from the diagonal generator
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
local notation "F₀" => induce k H
variable (X : FiniteModuleRep k H) (Y : FiniteModuleRep k (H ⊗[k] H))
variable (f : X ⟶ (restrict k (Bialgebra.comulAlgHom k H)).obj Y)

/-- The induced map on underlying vector spaces. -/
def extension : H ⊗[k] X.V →ₗ[k] Y.V :=
  TensorProduct.lift (((Y.ρ.toLinearMap ∘ₗ (l₀).toLinearMap).flip ∘ₗ f.hom.hom).flip)

omit [FiniteDimensional k H] in
theorem extension_tmul (a : H) (x : X.V) :
    extension k H X Y f (a ⊗ₜ[k] x) = Y.ρ ((l₀) a) (f.hom.hom x) := rfl

omit [FiniteDimensional k H] in
theorem extension_one (x : X.V) :
    extension k H X Y f ((1 : H) ⊗ₜ[k] x) = f.hom.hom x := by
  rw [extension_tmul, map_one, map_one, Module.End.one_apply]

omit [FiniteDimensional k H] in
theorem extension_term (a b c : H) (x : X.V) :
    extension k H X Y f ((a * antipode k b) ⊗ₜ[k] X.ρ c x) =
      Y.ρ ((l₀) a * ((antipode k b ⊗ₜ[k] (1 : H)) * comul (R := k) c))
        (f.hom.hom x) := by
  rw [extension_tmul, f.comm, ← mul_assoc, map_mul (l₀), map_mul Y.ρ,
    Module.End.mul_apply, map_mul Y.ρ, Module.End.mul_apply,
    map_mul Y.ρ, Module.End.mul_apply]
  rfl

theorem extension_comm_tmul (a b h : H) (x : X.V) :
    extension k H X Y f ((F₀ X).ρ (a ⊗ₜ[k] b) (h ⊗ₜ[k] x)) =
      Y.ρ (a ⊗ₜ[k] b) (extension k H X Y f (h ⊗ₜ[k] x)) := by
  let r := ℛ k b
  rw [induce_tmul k H X a b _ _ r, map_sum, extension_tmul, ← Module.End.mul_apply, ← map_mul]
  have eq : (a ⊗ₜ[k] b) * (l₀) h = (l₀) (a*h) * (1 ⊗ₜ[k] b) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [eq, ← strip k H b r, Finset.mul_sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => extension_term k H X Y f _ _ _ _

/-- Equivariance follows from the two coproduct cancellations. -/
def extend : F₀ X ⟶ Y where
  hom := ModuleCat.ofHom (extension k H X Y f)
  comm b z := by
    change H ⊗[k] X.V at z
    change extension k H X Y f ((F₀ X).ρ b z) = Y.ρ b (extension k H X Y f z)
    induction b with
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul a b =>
      induction z with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul h x => exact extension_comm_tmul k H X Y f a b h x

end Diagonal

end CatLib.FiniteModuleRep
