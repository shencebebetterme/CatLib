/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 05:43:54 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Hopf.RegularTest

/-! # The Cartier coboundary on tensors with two coefficients
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Hopf
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped ModuleCat
universe u
variable {k H : Type u} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]

open Coalgebra
variable (H) (W : ModuleCat.{u} k)
local notation "Z" => fun n W => tensorPower H n W

/-- Insert the coproduct in the first position. -/
def splitFirst : H ⊗[k] W →ₗ[k] H ⊗[k] (H ⊗[k] W) :=
  (TensorProduct.assoc k H H W).toLinearMap ∘ₗ (comul (R := k)).rTensor W

theorem splitFirst_natural {W W' : ModuleCat.{u} k} (f : W →ₗ[k] W') (t : H ⊗[k] W) :
    (f.lTensor H).lTensor H (splitFirst H W t) = splitFirst H W' (f.lTensor H t) := by
  induction t with
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul h w =>
    simp only [splitFirst, LinearMap.comp_apply, LinearMap.lTensor_tmul,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe]
    generalize comul (R := k) h = v
    induction v with
    | tmul a b => rfl
    | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]

/-- Alternately insert the coproduct into every factor of H, ending at
the coaction on the target. The first sign here is positive. -/
def cartierTail (β : W →ₗ[k] H ⊗[k] W) : (n : ℕ) → Z n W →ₗ[k] Z (n+1) W
  | 0 => β
  | n+1 => (show Z (n+1) W →ₗ[k] Z (n+2) W from splitFirst H (Z n W)) -
    (show Z (n+1) W →ₗ[k] Z (n+2) W from (cartierTail β n).lTensor H)

theorem cartierTail_zero (β : W →ₗ[k] H ⊗[k] W) (x : W) :
    cartierTail H W β 0 x = β x := rfl

theorem cartierTail_succ (β : W →ₗ[k] H ⊗[k] W) (n : ℕ) (t : H ⊗[k] Z n W) :
    cartierTail H W β (n+1) t =
      (show Z (n+2) W from splitFirst H (Z n W) t) -
        (show Z (n+2) W from (cartierTail H W β n).lTensor H t) := rfl

/-- The first coaction has sign +, the first coproduct has sign −,
and the last coaction has sign `(-1)^(n+1)`. -/
def cartier (X : ModuleCat.{u} k) (α : X →ₗ[k] H ⊗[k] X)
    (β : W →ₗ[k] H ⊗[k] W) (n : ℕ) (g : X →ₗ[k] Z n W) :
    X →ₗ[k] Z (n+1) W :=
  (show X →ₗ[k] Z (n+1) W from g.lTensor H ∘ₗ α) - cartierTail H W β n ∘ₗ g

end CatLib.DavydovYetter.Hopf
