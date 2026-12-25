/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:24:04 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Twisted
public import Mathlib.RingTheory.Bialgebra.Equiv


/-! # A gauge between twists acts by an isomorphism of bialgebras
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

variable (k H)

/-- Apply a unit on both tensor factors. -/
def square : Hˣ →* (T₂)ˣ :=
  Units.map (show H →* T₂ from {
    toFun a := a ⊗ₜ[k] a
    map_one' := rfl
    map_mul' a b := (Algebra.TensorProduct.tmul_mul_tmul a b a b).symm })

/-- Apply the coproduct to a unit. -/
def deltaUnit : Hˣ →* (T₂)ˣ := Units.map (Δ).toMonoidHom

variable {k H}
variable (a : Hˣ)

theorem square_apply : (square k H a).val = a.val ⊗ₜ[k] a.val := rfl

theorem inner_tensor (z : T₂) :
    Algebra.TensorProduct.map (innerAut k a).toAlgHom (innerAut k a).toAlgHom z =
      innerAut k (square k H a) z := by
  induction z using TensorProduct.inductionOn with
  | tmul b c =>
    change _ = (a.val ⊗ₜ[k] a.val) * (b ⊗ₜ[k] c) * (a.inv ⊗ₜ[k] a.inv)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem inner_counit (b : H) : ε (innerAut k a b) = ε b := by
  rw [map_inner, inner_fixed]
  exact mul_comm _ _

variable {x y : (H ⊗[k] H)ˣ}

theorem inner_twistedDelta (e : (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val) (b : H) :
    Algebra.TensorProduct.map (innerAut k a).toAlgHom (innerAut k a).toAlgHom (twistedDelta x b) =
      twistedDelta y (innerAut k a b) := by
  have p : square k H a * x = y * Units.map (Δ).toMonoidHom a := Units.ext e
  rw [inner_tensor]
  change innerAut k (square k H a) (innerAut k x (Δ b)) = innerAut k y (Δ (innerAut k a b))
  rw [map_inner, inner_comp, inner_comp, p]

/-- Gauge equivalence induces an isomorphism without requiring either twist
or the gauge to be normalized. -/
def gaugeIso (hx : TwistEquation k x) (hy : TwistEquation k y)
    (e : (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val) :
    letI := twistedBialgebra x hx
    letI := twistedBialgebra y hy
    Twisted x ≃ₐc[k] Twisted y := by
  letI := twistedBialgebra x hx
  letI := twistedBialgebra y hy
  exact BialgEquiv.ofAlgEquiv (show Twisted x ≃ₐ[k] Twisted y from innerAut k a)
    (AlgHom.ext (inner_counit a)) (AlgHom.ext (inner_twistedDelta a e))

theorem gaugeIso_apply (hx : TwistEquation k x) (hy : TwistEquation k y)
    (e : (a.val ⊗ₜ[k] a.val) * x.val = y.val * Δ a.val) (b : H) :
    letI := twistedBialgebra x hx
    letI := twistedBialgebra y hy
    gaugeIso a hx hy e b = a.val * b * a.inv := rfl

end CatLib.ModuleObjects.Diagonal.Bar
