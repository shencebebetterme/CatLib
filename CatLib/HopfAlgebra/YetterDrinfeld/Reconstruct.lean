/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:35:26 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.ReconstructLinear
public import CatLib.HopfAlgebra.YetterDrinfeld.ReconstructHexagon

/-! # Reconstructing the action on a central comodule (EGNO 7.15.3)

The counit and hexagon of the half-braiding turn the coefficient operators
into a unital left action. The recovery theorem from §5.4.1 also shows that
an intertwining comodule map lifts uniquely to a morphism in the center.
No finite-dimensionality or antipode hypothesis on the bialgebra is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open CategoryTheory MonoidalCategory FiniteRightComodule MatrixCoefficient
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [Bialgebra k H] (Z : Center (FiniteRightComodule k H))
local notation "C" => FiniteRightComodule k H
local notation "U" => FiniteRightComodule.forget k H

/-- The coefficient of the unit comodule is one and its crossing acts trivially. -/
theorem linearAction_one : linearAction k H Z 1 = 1 := by
  apply LinearMap.ext
  intro z
  have h := linearAction_contract k H Z (unit k H) (unitEquiv k H).toLinearMap
    ((unitEquiv k H).symm 1) z
  rw [unit_coact, contractLeft_tmul, gamma_unit, finiteRational.contract_tmul,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, one_smul, one_smul] at h
  exact h

/-- The coefficient of the tensor product is the ordered product of coefficients.
The hexagon expresses its action as the same ordered product of operators. -/
theorem linearAction_mul (a b : H) :
    linearAction k H Z (a * b) = linearAction k H Z a * linearAction k H Z b := by
  obtain ⟨X, φ, x, rfl⟩ := exists_coefficient k H a
  obtain ⟨Y, ψ, y, rfl⟩ := exists_coefficient k H b
  have e : contractLeft H (tensorForm U X Y φ ψ)
      ((tensor X Y).coaction.coact ((tensorEquiv X Y).symm (x ⊗ₜ[k] y))) =
      contractLeft H φ (X.coaction.coact x) * contractLeft H ψ (Y.coaction.coact y) := by
    rw [tensor_coact]
    exact contractLeft_combine k H X Y φ ψ _ _
  apply LinearMap.ext
  intro z
  rw [← e, Module.End.mul_apply, linearAction_contract k H Z X φ x,
    linearAction_contract k H Z Y ψ y]
  exact (linearAction_contract k H Z (tensor X Y) (tensorForm U X Y φ ψ)
    ((tensorEquiv X Y).symm (x ⊗ₜ[k] y)) z).trans (contract_gamma_tensor k H Z X Y φ ψ x y z)

/-- The left bialgebra action extracted from a central right comodule. -/
def action : H →ₐ[k] Module.End k Z.1.obj :=
  AlgHom.ofLinearMap (linearAction k H Z) (linearAction_one k H Z) (linearAction_mul k H Z)

/-- Evaluate the reconstructed action directly on a coefficient of any comodule. -/
theorem action_contract (X : C) (φ : Module.Dual k X.obj) (x : X.obj) (z : Z.1.obj) :
    action k H Z (contractLeft H φ (X.coaction.coact x)) z =
      finiteRational.contract Z.1.obj φ (gamma k H Z X (x ⊗ₜ[k] z)) :=
  linearAction_contract k H Z X φ x z

/-- The inverse half-braiding is `γ(x ⊗ z) = ∑ (x₁ • z) ⊗ x₀`. -/
theorem gamma_apply (X : C) (x : X.obj) (z : Z.1.obj) :
    gamma k H Z X (x ⊗ₜ[k] z) =
      actionTensor k H (action k H Z).toLinearMap z (X.coaction.coact x) :=
  gamma_linearAction k H Z X x z

theorem action_unique (ρ : H →ₐ[k] Module.End k Z.1.obj)
    (h : ∀ (X : C) (x : X.obj) (z : Z.1.obj),
      gamma k H Z X (x ⊗ₜ[k] z) = actionTensor k H ρ.toLinearMap z (X.coaction.coact x)) :
    ρ = action k H Z :=
  AlgHom.toLinearMap_injective (linearAction_unique k H Z ρ.toLinearMap h)

variable {Z} {W : Center (FiniteRightComodule k H)}

/-- A morphism in the center intertwines the reconstructed left actions. -/
theorem action_comm (f : Z ⟶ W) (a : H) (z : Z.1.obj) :
    linear f.f (action k H Z a z) = action k H W a (linear f.f z) := by
  obtain ⟨X, φ, x, rfl⟩ := exists_coefficient k H a
  rw [action_contract, action_contract, gamma_comm, finiteRational.contract_rTensor]

/-- Conversely, intertwining the actions implies the compatibility required
of a morphism in the center. -/
theorem comm_of_action (f : Z.1 ⟶ W.1)
    (h : ∀ (a : H) (z : Z.1.obj), linear f (action k H Z a z) = action k H W a (linear f z))
    (X : C) : (f ▷ X) ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ (X ◁ f) := by
  have p (x : X.obj) (z : Z.1.obj) :
      gamma k H W X (x ⊗ₜ[k] linear f z) =
        (linear f).rTensor X.obj (gamma k H Z X (x ⊗ₜ[k] z)) := by
    apply finiteRational.contract_ext
    intro φ
    rw [finiteRational.contract_rTensor, ← action_contract, ← action_contract, h]
  have e : (X ◁ f) ≫ (W.2.β X).inv = (Z.2.β X).inv ≫ (f ▷ X) := by
    apply FiniteRightComodule.hom_ext
    intro t
    apply (tensorEquiv W.1 X).injective
    obtain ⟨t, rfl⟩ := (tensorEquiv X Z.1).symm.surjective t
    induction t using TensorProduct.inductionOn with
    | tmul x z => exact p x z
    | add t s ht hs => simp only [map_add, ht, hs]
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at e
  exact e.symm

/-- The lift of an intertwining comodule map to the center is unique. -/
theorem existsUnique_centerHom (f : Z.1 ⟶ W.1)
    (h : ∀ (a : H) (z : Z.1.obj), linear f (action k H Z a z) = action k H W a (linear f z)) :
    ∃! g : Z ⟶ W, g.f = f :=
  ⟨⟨f, comm_of_action k H f h⟩, rfl, fun g hg => Center.ext g _ hg⟩

end CatLib.YetterDrinfeld
