/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:29:47 +08:00
-/
module

public import CatLib.Modular.WZW.CartanHexagon
public import CatLib.Modular.WZW.RootCrossing
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braiding on the rank-one weight category

For a fixed simple root both hexagons are identities on the underlying
vector spaces, by the two coproduct formulas and Cartan conjugation.
When there is only one node, these operators are graded intertwiners
and give the braiding of the full weight category.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory MonoidalCategory Module QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType) (k : ℕ) (i : Fin t.rank) (X Y Z : t.WeightModules k)
local notation "α₀" => TensorProduct.assoc ℂ X.obj.V Y.obj.V Z.obj.V
local notation "C₀" => t.cartanSwap k
local notation "B₀" => t.rootSwap k i
local notation "O₀" => RootFactor.outerAction X Y Z i
local notation "m₀" => t.rootOrder k i

theorem rootSwap_forward (v : X.obj.V ⊗[ℂ] Y.obj.V ⊗[ℂ] Z.obj.V) :
    TensorProduct.assoc ℂ Y.obj.V Z.obj.V X.obj.V (B₀ X (Y ⊗ Z) ((α₀) v)) =
      (B₀ X Z).toLinearMap.lTensor Y.obj.V
        (TensorProduct.assoc ℂ Y.obj.V X.obj.V Z.obj.V
          ((B₀ X Y).toLinearMap.rTensor Z.obj.V v)) := by
  have e := RootFactor.action_deltaLast X Y Z i m₀ (t.rootCoefficient_zero k i le_rfl) v
  change X.obj.tensorAction (Y ⊗ Z).obj (t.rootFactor k i) ((α₀) v) =
    O₀ .neg m₀ ((α₀) ((X.obj.tensorAction Y.obj (t.rootFactor k i)).rTensor Z.obj.V v)) at e
  rw [t.rootFactor_action, t.rootFactor_action] at e
  change TensorProduct.assoc ℂ Y.obj.V Z.obj.V X.obj.V
    (C₀ X (Y ⊗ Z) ((X.simpleRootFactor (Y ⊗ Z) i).toLinearMap ((α₀) v))) =
    (B₀ X Z).toLinearMap.lTensor Y.obj.V
      (TensorProduct.assoc ℂ Y.obj.V X.obj.V Z.obj.V
        (((C₀ X Y).toLinearMap ∘ₗ (X.simpleRootFactor Y i).toLinearMap).rTensor Z.obj.V v))
  rw [e, LinearMap.rTensor_comp_apply]
  exact LinearMap.congr_fun (t.cartanSwap_forward k i X Y Z)
    ((X.simpleRootFactor Y i).toLinearMap.rTensor Z.obj.V v)

theorem rootSwap_reverse (v : X.obj.V ⊗[ℂ] (Y.obj.V ⊗[ℂ] Z.obj.V)) :
    (TensorProduct.assoc ℂ Z.obj.V X.obj.V Y.obj.V).symm (B₀ (X ⊗ Y) Z ((α₀).symm v)) =
      (B₀ X Z).toLinearMap.rTensor Y.obj.V
        ((TensorProduct.assoc ℂ X.obj.V Z.obj.V Y.obj.V).symm
          ((B₀ Y Z).toLinearMap.lTensor X.obj.V v)) := by
  have e := RootFactor.action_deltaFirst X Y Z i m₀ (t.rootCoefficient_zero k i le_rfl)
    ((α₀).symm v)
  rw [LinearEquiv.apply_symm_apply] at e
  change (α₀) ((X ⊗ Y).obj.tensorAction Z.obj (t.rootFactor k i) ((α₀).symm v)) =
    O₀ .pos m₀ ((Y.obj.tensorAction Z.obj (t.rootFactor k i)).lTensor X.obj.V v) at e
  rw [t.rootFactor_action, t.rootFactor_action] at e
  change (TensorProduct.assoc ℂ Z.obj.V X.obj.V Y.obj.V).symm
    (C₀ (X ⊗ Y) Z (((X ⊗ Y).simpleRootFactor Z i).toLinearMap ((α₀).symm v))) =
    (B₀ X Z).toLinearMap.rTensor Y.obj.V
      ((TensorProduct.assoc ℂ X.obj.V Z.obj.V Y.obj.V).symm
        (((C₀ Y Z).toLinearMap ∘ₗ (Y.simpleRootFactor Z i).toLinearMap).lTensor X.obj.V v))
  have h := congrArg (α₀).symm e
  rw [LinearEquiv.symm_apply_apply] at h
  rw [LinearMap.lTensor_comp_apply]
  refine Eq.trans (congrArg (fun w : X.obj.V ⊗[ℂ] Y.obj.V ⊗[ℂ] Z.obj.V =>
    (TensorProduct.assoc ℂ Z.obj.V X.obj.V Y.obj.V).symm (C₀ (X ⊗ Y) Z w)) h) ?_
  exact LinearMap.congr_fun (t.cartanSwap_reverse k i X Y Z)
    ((Y.simpleRootFactor Z i).toLinearMap.lTensor X.obj.V v)

/-- The simple-root series is a braiding when the Dynkin diagram has one node. -/
@[instance_reducible] def rootBraiding (hi : ∀ j, j = i) : BraidedCategory (t.WeightModules k) where
  braiding X Y := t.rootCrossing k i X Y hi
  braiding_naturality_right X _ _ f := t.rootCrossing_natural k i X _ hi (𝟙 X) f
  braiding_naturality_left f Z := t.rootCrossing_natural k i _ Z hi f (𝟙 Z)
  hexagon_forward X Y Z := by
    apply WeightModule.hom_ext
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext (t.rootSwap_forward k i X Y Z)
  hexagon_reverse X Y Z := by
    apply WeightModule.hom_ext
    apply FiniteModuleRep.hom_ext
    apply ModuleCat.hom_ext
    exact LinearMap.ext (t.rootSwap_reverse k i X Y Z)

/-- The braiding on all integrally graded A₁ modules at level `k`. -/
abbrev braidingA1 (k : ℕ) : BraidedCategory ((DynkinType.A 1).WeightModules k) :=
  (DynkinType.A 1).rootBraiding k 0 (fun _ => Subsingleton.elim _ _)

end CatLib.WZW.DynkinType
