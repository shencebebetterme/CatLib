/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:41:27 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.Colinear
public import CatLib.HopfAlgebra.YetterDrinfeld.CrossingHalfBraiding

/-! # From a Yetter–Drinfeld module to the center (EGNO 7.15.3)

Equation (7.48) makes the crossing colinear. Its inverse gives the
half-braiding in Mathlib's convention, and reconstruction recovers
precisely the original action.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open CategoryTheory MonoidalCategory FiniteRightComodule
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K]
local notation "C" => FiniteRightComodule k (Coopposite K)

variable (Z : FiniteRightComodule k (Coopposite K)) (ρ : K →ₐ[k] Module.End k Z.obj)

/-- The crossing in the underlying vector spaces of the comodule tensor products. -/
def crossingLinear (X : C) : (X ⊗ Z).obj →ₗ[k] (Z ⊗ X).obj :=
  (tensorEquiv Z X).symm.toLinearMap ∘ₗ crossing k (Coopposite K) ρ X ∘ₗ
    (tensorEquiv X Z).toLinearMap

theorem crossingLinear_apply (X : C) (x : X.obj) (z : Z.obj) :
    onTensors k K Z X (crossingLinear k K Z ρ X) (x ⊗ₜ[k] z) =
      actFirst k K ρ z (X.leftCoaction.coact x) := by
  simp only [onTensors, crossingLinear, LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact crossing_tmul k (Coopposite K) ρ X x z

variable (hρ : Compatible k K Z.leftCoaction.coact ρ)

/-- The inverse half-braiding as a comodule map. -/
def crossingHom (X : C) : X ⊗ Z ⟶ Z ⊗ X :=
  leftHomMk (crossingLinear k K Z ρ X) (by
    apply (colinear_iff k K Z X ρ _ (crossingLinear_apply k K Z ρ X)).mpr
    intro x z
    rw [(compatible_iff k K _ _).mp hρ z])

/-- A compatible left action on the left comodule Z makes Z central. -/
def lift (h : HasBijectiveAntipode k K) (Z : C) (ρ : K →ₐ[k] Module.End k Z.obj)
    (hρ : Compatible k K Z.leftCoaction.coact ρ) : Center C :=
  letI := Coopposite.hopfAlgebra h
  ⟨Z, halfBraidingOfAction k (Coopposite K) Z ρ (crossingHom k K Z ρ hρ)
    (crossingLinear_apply k K Z ρ)⟩

/-- The inverse half-braiding of the lift acts by the coefficient leg. -/
theorem gamma_lift (h : HasBijectiveAntipode k K) (Z : C) (ρ : K →ₐ[k] Module.End k Z.obj)
    (hρ : Compatible k K Z.leftCoaction.coact ρ) (X : C) (x : X.obj) (z : Z.obj) :
    gamma k (Coopposite K) (lift k K h Z ρ hρ) X (x ⊗ₜ[k] z) =
      actFirst k K ρ z (X.leftCoaction.coact x) :=
  crossingLinear_apply k K Z ρ X x z

/-- Recovering the action from the half-braiding is a left inverse to the lift. -/
theorem action_lift (h : HasBijectiveAntipode k K) (Z : C) (ρ : K →ₐ[k] Module.End k Z.obj)
    (hρ : Compatible k K Z.leftCoaction.coact ρ) :
    action k (Coopposite K) (lift k K h Z ρ hρ) = ρ :=
  (action_unique k (Coopposite K) (lift k K h Z ρ hρ) ρ (gamma_lift k K h Z ρ hρ)).symm

end CatLib.YetterDrinfeld
