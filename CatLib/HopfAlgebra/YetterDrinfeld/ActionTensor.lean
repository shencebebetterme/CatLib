/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:38:01 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.Reconstruct
public import CatLib.HopfAlgebra.ComoduleTensor.DualPairing

/-!
# Tensor products of reconstructed Yetter–Drinfeld actions

In the center of **right** `H`-comodules, the inverse crossing moves a vector
past the left tensor factor first. Its action on that factor uses the second
leg of the coproduct of the coefficient. For **left** `K`-comodules we take
`H = Kᶜᵒᵖ`, so this becomes the ordinary diagonal `K`-action, as in the
erratum to EGNO Definition 7.15.2 on page 166.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open CategoryTheory MonoidalCategory FiniteRightComodule Coalgebra
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H]
local notation "C" => FiniteRightComodule k H

/-- The central unit crosses any comodule by the ordinary flip. -/
theorem gamma_center_unit (X : C) (x : X.obj) (r : k) :
    gamma k H (𝟙_ (Center C)) X (x ⊗ₜ[k] (unitEquiv k H).symm r) =
      (unitEquiv k H).symm r ⊗ₜ[k] x :=
  congrArg (fun f : (𝟙_ C) ⊗ X ⟶ (𝟙_ C) ⊗ X =>
    tensorEquiv (𝟙_ C) X (linear f ((tensorEquiv (𝟙_ C) X).symm
      ((unitEquiv k H).symm r ⊗ₜ[k] x)))) (λ_ X).hom_inv_id

/-- The action on the unit is the counit. -/
theorem action_unit (h : H) (r : k) :
    unitEquiv k H (action k H (𝟙_ (Center C)) h ((unitEquiv k H).symm r)) =
      counit (R := k) h * r := by
  obtain ⟨X, φ, x, rfl⟩ := exists_coefficient k H h
  rw [action_contract, gamma_center_unit, finiteRational.contract_tmul,
    RightCoaction.counit_contractLeft, map_smul, LinearEquiv.apply_symm_apply]
  rfl

variable (Z W : Center (FiniteRightComodule k H))

/-- Contract the final comodule leg after reassociation. -/
private theorem contract_assoc_inv (X : C) (φ : Module.Dual k X.obj)
    (z : Z.1.obj) (t : (W.1 ⊗ X).obj) :
    tensorEquiv Z.1 W.1 (finiteRational.contract (Z.1 ⊗ W.1).obj φ
      (tensorEquiv (Z.1 ⊗ W.1) X (linear (α_ Z.1 W.1 X).inv
        ((tensorEquiv Z.1 (W.1 ⊗ X)).symm (z ⊗ₜ[k] t))))) =
      z ⊗ₜ[k] finiteRational.contract W.1.obj φ (tensorEquiv W.1 X t) := by
  obtain ⟨t, rfl⟩ := (tensorEquiv W.1 X).symm.surjective t
  rw [LinearEquiv.apply_symm_apply]
  induction t using TensorProduct.inductionOn with
  | tmul w x =>
    rw [assoc_inv_tmul, LinearEquiv.apply_symm_apply, finiteRational.contract_tmul,
      map_smul, LinearEquiv.apply_symm_apply, finiteRational.contract_tmul, TensorProduct.tmul_smul]
  | add t s ht hs => simp only [map_add, TensorProduct.tmul_add, ht, hs]

/-- After crossing the first factor, cross the second and contract the output. -/
private def crossTail (X : C) (φ : Module.Dual k X.obj) (w : W.1.obj) :
    Z.1.obj ⊗[k] X.obj →ₗ[k] Z.1.obj ⊗[k] W.1.obj :=
  (tensorEquiv Z.1 W.1).toLinearMap ∘ₗ
    finiteRational.contract (Z.1 ⊗ W.1).obj φ ∘ₗ
    (tensorEquiv (Z.1 ⊗ W.1) X).toLinearMap ∘ₗ
    linear ((α_ Z.1 X W.1).hom ≫ Z.1 ◁ (W.2.β X).inv ≫ (α_ Z.1 W.1 X).inv) ∘ₗ
    (tensorEquiv (Z.1 ⊗ X) W.1).symm.toLinearMap ∘ₗ
    (TensorProduct.mk k (Z.1 ⊗ X).obj W.1.obj).flip w ∘ₗ
    (tensorEquiv Z.1 X).symm.toLinearMap

private theorem crossTail_tmul (X : C) (φ : Module.Dual k X.obj) (w : W.1.obj)
    (z : Z.1.obj) (x : X.obj) :
    crossTail k H Z W X φ w (z ⊗ₜ[k] x) =
      z ⊗ₜ[k] action k H W (contractLeft H φ (X.coaction.coact x)) w := by
  rw [action_contract]
  exact contract_assoc_inv k H Z W X φ z
    (linear (W.2.β X).inv ((tensorEquiv X W.1).symm (x ⊗ₜ[k] w)))

private theorem contract_gamma_center_tensor (X : C) (φ : Module.Dual k X.obj)
    (x : X.obj) (z : Z.1.obj) (w : W.1.obj) :
    tensorEquiv Z.1 W.1 (finiteRational.contract (Z ⊗ W).1.obj φ
      (gamma k H (Z ⊗ W) X (x ⊗ₜ[k] (tensorEquiv Z.1 W.1).symm (z ⊗ₜ[k] w)))) =
      crossTail k H Z W X φ w (gamma k H Z X (x ⊗ₜ[k] z)) := by
  let f := (Z.2.β X).inv ▷ W.1 ≫ (α_ Z.1 X W.1).hom ≫ Z.1 ◁ (W.2.β X).inv ≫
    (α_ Z.1 W.1 X).inv
  change tensorEquiv Z.1 W.1 (finiteRational.contract (Z.1 ⊗ W.1).obj φ
    (tensorEquiv (Z.1 ⊗ W.1) X (linear f (linear (α_ X Z.1 W.1).inv
      ((tensorEquiv X (Z.1 ⊗ W.1)).symm (x ⊗ₜ[k] (tensorEquiv Z.1 W.1).symm
        (z ⊗ₜ[k] w))))))) = _
  rw [assoc_inv_tmul]
  rfl

/-- The reconstructed action on a tensor product of central right comodules
uses `∑ (h₂ • z) ⊗ (h₁ • w)`. The flip disappears for left comodules. -/
theorem action_tensor (h : H) (z : Z.1.obj) (w : W.1.obj) :
    tensorEquiv Z.1 W.1 (action k H (Z ⊗ W) h ((tensorEquiv Z.1 W.1).symm (z ⊗ₜ[k] w))) =
      TensorProduct.map ((action k H Z).toLinearMap.flip z) ((action k H W).toLinearMap.flip w)
        (TensorProduct.comm k H H (comul h)) := by
  obtain ⟨X, φ, x, rfl⟩ := exists_coefficient k H h
  rw [action_contract, contract_gamma_center_tensor, gamma_apply, RightCoaction.comul_contractLeft]
  induction X.coaction.coact x using TensorProduct.inductionOn with
  | tmul y b =>
    rw [actionTensor_tmul, crossTail_tmul, LinearMap.rTensor_tmul, TensorProduct.comm_tmul,
      TensorProduct.map_tmul]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

end CatLib.YetterDrinfeld
