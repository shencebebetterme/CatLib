/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:30:39 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Center

/-! # The crossing of an action with a right coaction

The crossing γ in EGNO §7.15 is the inverse of the half-braiding β
in Mathlib. The formula for γ first takes the coaction of the input,
then acts on the other vector by its coefficient.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open CategoryTheory MonoidalCategory FiniteRightComodule
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k]

section Tensor
variable [AddCommGroup H] [Module k H]
    {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- Act by the second tensor factor and move the first one to the right. -/
def actionTensor (ρ : H →ₗ[k] Module.End k V) (z : V) : W ⊗[k] H →ₗ[k] V ⊗[k] W :=
  ((LinearMap.applyₗ (R := k) z) ∘ₗ ρ).rTensor W ∘ₗ (TensorProduct.comm k W H).toLinearMap

@[simp] theorem actionTensor_tmul (ρ : H →ₗ[k] Module.End k V) (z : V) (x : W) (h : H) :
    actionTensor k H ρ z (x ⊗ₜ[k] h) = ρ h z ⊗ₜ[k] x := rfl

/-- Contraction extracts the operator evaluated at a matrix coefficient. -/
theorem contract_actionTensor (ρ : H →ₗ[k] Module.End k V) (z : V)
    (φ : Module.Dual k W) (t : W ⊗[k] H) :
    finiteRational.contract V φ (actionTensor k H ρ z t) = ρ (contractLeft H φ t) z := by
  induction t using TensorProduct.inductionOn with
  | tmul x h => simp only [actionTensor_tmul, finiteRational.contract_tmul, contractLeft_tmul,
      map_smul, LinearMap.smul_apply]
  | add t s ht hs => simp only [map_add, LinearMap.add_apply, ht, hs]

end Tensor

variable [Ring H] [Bialgebra k H] (Z : Center (FiniteRightComodule k H))

/-- The inverse half-braiding on the underlying vector spaces. -/
def gamma (X : FiniteRightComodule k H) :
    X.obj ⊗[k] Z.1.obj →ₗ[k] Z.1.obj ⊗[k] X.obj :=
  (tensorEquiv Z.1 X).toLinearMap ∘ₗ linear (Z.2.β X).inv ∘ₗ
    (tensorEquiv X Z.1).symm.toLinearMap

/-- Naturality of the inverse half-braiding in its comodule variable. -/
theorem gamma_naturality {X Y : FiniteRightComodule k H} (f : X ⟶ Y)
    (x : X.obj) (z : Z.1.obj) :
    gamma k H Z Y (linear f x ⊗ₜ[k] z) =
      (linear f).lTensor Z.1.obj (gamma k H Z X (x ⊗ₜ[k] z)) := by
  have e : (f ▷ Z.1) ≫ (Z.2.β Y).inv = (Z.2.β X).inv ≫ (Z.1 ◁ f) := by
    rw [Iso.comp_inv_eq, Category.assoc, Z.2.naturality, Iso.inv_hom_id_assoc]
  exact congrArg (fun p : X ⊗ Z.1 ⟶ Z.1 ⊗ Y =>
    tensorEquiv Z.1 Y (linear p ((tensorEquiv X Z.1).symm (x ⊗ₜ[k] z)))) e

/-- A morphism in the center intertwines the crossings. -/
theorem gamma_comm {Z W : Center (FiniteRightComodule k H)} (f : Z ⟶ W)
    (X : FiniteRightComodule k H) (x : X.obj) (z : Z.1.obj) :
    gamma k H W X (x ⊗ₜ[k] linear f.f z) =
      (linear f.f).rTensor X.obj (gamma k H Z X (x ⊗ₜ[k] z)) := by
  have e : (X ◁ f.f) ≫ (W.2.β X).inv = (Z.2.β X).inv ≫ (f.f ▷ X) := by
    rw [Iso.comp_inv_eq, Category.assoc, f.comm, Iso.inv_hom_id_assoc]
  exact congrArg (fun p : X ⊗ Z.1 ⟶ W.1 ⊗ X =>
    tensorEquiv W.1 X (linear p ((tensorEquiv X Z.1).symm (x ⊗ₜ[k] z)))) e

end CatLib.YetterDrinfeld
