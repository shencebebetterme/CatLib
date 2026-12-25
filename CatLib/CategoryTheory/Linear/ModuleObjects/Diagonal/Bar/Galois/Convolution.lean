/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:28:04 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Diagonal.Bar.Galois.Canonical


/-! # Composition of regular translation maps by convolution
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

variable (f g : H →ₗ[k] H)

/-- Apply f to the first coproduct factor before multiplying on the left. -/
def translation : T₂ →ₗ[k] T₂ :=
  canonical ((f.rTensor H).comp (comul (R := k)))

theorem translation_tmul (a b : H) :
    translation f (a ⊗ₜ[k] b) = (a ⊗ₜ[k] 1) * f.rTensor H (comul (R := k) b) := rfl

def combine : T₂ →ₗ[k] H := (LinearMap.mul' k H).comp (TensorProduct.map f g)

theorem combine_apply (a : H) (t : T₂) :
    (combine f g).rTensor H ((TensorProduct.assoc k H H H).symm (a ⊗ₜ[k] t)) =
      (f a ⊗ₜ[k] 1) * g.rTensor H t := by
  induction t using TensorProduct.inductionOn with
  | tmul b c =>
    rw [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rfl
  | add x y hx hy =>
    rw [TensorProduct.tmul_add, map_add, map_add, map_add, hx, hy, mul_add]

theorem translation_first (t : T₂) :
    translation g (f.rTensor H t) =
      (combine f g).rTensor H ((TensorProduct.assoc k H H H).symm
        ((comul (R := k)).lTensor H t)) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, translation_tmul, LinearMap.lTensor_tmul, combine_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]

theorem translation_comp (a : H) :
    translation g (f.rTensor H (comul (R := k) a)) =
      ((combine f g).comp (comul (R := k))).rTensor H (comul a) := by
  rw [translation_first, coassoc_symm_apply, LinearMap.rTensor_comp_apply]

theorem translation_cancel
    (h : (combine f g).comp (comul (R := k)) =
      (Algebra.linearMap k H).comp (counit (R := k))) :
    Function.LeftInverse (translation g) (translation f) := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    rw [translation_tmul]
    change canonical _ _ = _
    rw [canonical_left]
    change (a ⊗ₜ[k] 1) * translation g (f.rTensor H (comul b)) = _
    rw [translation_comp, h, LinearMap.rTensor_comp_apply, rTensor_counit_comul,
      LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one, Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end CatLib.ModuleObjects.Diagonal.Bar.Galois
