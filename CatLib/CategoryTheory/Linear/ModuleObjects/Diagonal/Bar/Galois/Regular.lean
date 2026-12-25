/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:25:44 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Gauge


/-! # One-sided twists and the regular module coalgebra
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar.Galois
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
open scoped TensorProduct
variable {k H : Type u} [CommRing k] [Ring H] [Bialgebra k H]
open CatLib.TensorNerve Coalgebra
local notation "𝒱" => Ground k
local notation "𝒞" => ModuleObjects k H (Ground k)
local notation "U" => forget k H (Ground k)
open SimplexCategory Simplicial
variable {l m n : ℕ}
open CatLib.Cosimplicial
local notation "T₂" => H ⊗[k] H
local notation "T₃" => H ⊗[k] (H ⊗[k] H)
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "ε" => Bialgebra.counitAlgHom k H

/-- A coproduct is a morphism of left H-modules, with the diagonal action
on its target. -/
def Equivariant (d : H →ₗ[k] T₂) : Prop := ∀ a b, d (a*b) = Δ a * d b

def Coassociative (d : H →ₗ[k] T₂) : Prop :=
  ∀ a, TensorProduct.assoc k H H H (d.rTensor H (d a)) = d.lTensor H (d a)

/-- Right multiplication on the output of the coproduct. -/
def right (z : T₂) : H →ₗ[k] T₂ :=
  (LinearMap.mulRight k z).comp (Δ).toLinearMap

theorem right_apply (z : T₂) (a : H) : right z a = Δ a * z := rfl

@[simp] theorem right_one (z : T₂) : right z 1 = z := by
  rw [right_apply, map_one, one_mul]

theorem right_equivariant (z : T₂) : Equivariant (right z) := by
  intro a b
  rw [right_apply, right_apply, map_mul, mul_assoc]

/-- No choice of a basis or finiteness hypothesis is required. -/
theorem eq_right {d : H →ₗ[k] T₂} (h : Equivariant d) : d = right (d 1) := by
  apply LinearMap.ext
  intro a
  rw [right_apply, ← h, mul_one]

theorem right_first (z t : T₂) :
    TensorProduct.assoc k H H H ((right z).rTensor H t) = firstDelta k H Δ t * firstPair k H z := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    let p := Algebra.TensorProduct.assoc k k k H H H
    change p ((Δ a * z) ⊗ₜ[k] b) = p (Δ a ⊗ₜ[k] b) * firstPair k H z
    rw [firstPair_eq, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_mul]

theorem right_last (z t : T₂) :
    (right z).lTensor H t = lastDelta k H Δ t * lastPair k H z := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    change a ⊗ₜ[k] (Δ b * z) = (a ⊗ₜ[k] Δ b) * (1 ⊗ₜ[k] z)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_mul]

theorem coassoc_iff (z : T₂) :
    Coassociative (right z) ↔ firstDelta k H Δ z * firstPair k H z =
      lastDelta k H Δ z * lastPair k H z := by
  constructor
  · intro h
    have t := h 1
    rwa [right_one, right_first, right_last] at t
  · intro h a
    have e : firstDelta k H Δ (Δ a) = lastDelta k H Δ (Δ a) := coassoc_apply a
    rw [right_first, right_last, right_apply, map_mul, map_mul, mul_assoc, mul_assoc, e, h]

/-- Coassociativity on the regular module is exactly the twist equation
for the inverse two-tensor. -/
theorem coassoc_inv (x : (T₂)ˣ) :
    Coassociative (right x.inv) ↔ TwistEquation k x := by
  let p := Units.map (firstPair k H).toMonoidHom x * Units.map (firstDelta k H Δ).toMonoidHom x
  let q := Units.map (lastPair k H).toMonoidHom x * Units.map (lastDelta k H Δ).toMonoidHom x
  rw [coassoc_iff]
  have e : p⁻¹ = q⁻¹ ↔ q = p := inv_inj.trans eq_comm
  exact ⟨fun h => congrArg Units.val (e.mp (Units.ext h)),
    fun h => congrArg Units.val (e.mpr (Units.ext h))⟩

end CatLib.ModuleObjects.Diagonal.Bar.Galois
