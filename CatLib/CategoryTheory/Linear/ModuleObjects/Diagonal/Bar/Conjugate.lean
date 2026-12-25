/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:21:55 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Inner
public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Twists


/-! # Coproducts conjugated by an arbitrary tensor unit
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Diagonal.Bar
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
variable (x : (H ⊗[k] H)ˣ)

/-- The algebra homomorphism h ↦ x Δ(h) x⁻¹. -/
def twistedDelta : H →ₐ[k] T₂ := (innerAut k x).toAlgHom.comp Δ

theorem twistedDelta_apply (a : H) :
    twistedDelta x a = x.val * comul (R := k) a * x.inv := rfl

theorem firstPair_eq (u : T₂) :
    firstPair k H u = Algebra.TensorProduct.assoc k k k H H H (u ⊗ₜ[k] 1) := by
  induction u using TensorProduct.inductionOn with
  | tmul a b => rfl
  | add a b ha hb => rw [map_add, TensorProduct.add_tmul, map_add, ha,hb]

theorem twist_first (z : T₂) :
    firstDelta k H (twistedDelta x) z =
      innerAut k (Units.map (firstPair k H).toMonoidHom x) (firstDelta k H Δ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    let p := Algebra.TensorProduct.assoc k k k H H H
    change p (twistedDelta x a ⊗ₜ[k] b) =
      firstPair k H x.val * p (Δ a ⊗ₜ[k] b) * firstPair k H x.inv
    rw [firstPair_eq, firstPair_eq, ← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem twist_last (z : T₂) :
    lastDelta k H (twistedDelta x) z =
      innerAut k (Units.map (lastPair k H).toMonoidHom x) (lastDelta k H Δ z) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    change a ⊗ₜ[k] twistedDelta x b =
      (1 ⊗ₜ[k] x.val) * (a ⊗ₜ[k] Δ b) * (1 ⊗ₜ[k] x.inv)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rfl
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem twist_coassoc (h : TwistEquation k x) (a : H) :
    firstDelta k H (twistedDelta x) (twistedDelta x a) =
      lastDelta k H (twistedDelta x) (twistedDelta x a) := by
  have e : Units.map (firstPair k H).toMonoidHom x * Units.map (firstDelta k H Δ).toMonoidHom x =
      Units.map (lastPair k H).toMonoidHom x * Units.map (lastDelta k H Δ).toMonoidHom x :=
    Units.ext h.symm
  have d : firstDelta k H Δ (Δ a) = lastDelta k H Δ (Δ a) := coassoc_apply a
  rw [twist_first, twist_last]
  change innerAut k _ (firstDelta k H Δ (innerAut k x (Δ a))) =
    innerAut k _ (lastDelta k H Δ (innerAut k x (Δ a)))
  rw [map_inner, map_inner, inner_comp, inner_comp, e, d]

end CatLib.ModuleObjects.Diagonal.Bar
