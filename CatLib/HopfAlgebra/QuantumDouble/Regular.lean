/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:15:50 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.RegularTensor
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # Natural transformations from the regular tensor functor

In EGNO §7.14 the regular representation detects the tensor underlying
a natural transformation `H ⊗ − ⟶ − ⊗ B`. Naturality along the orbit maps
determines its values on `1 ⊗ x`, and freeness then determines each component.
This computation does not require the natural transformation to be invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (B : FiniteModuleRep k H)

local notation "L" => regular k H

/-- Apply the orbit map of the input vector to the first leg of the tensor. -/
def orbitTensor (t : H ⊗[k] B.V) (X : FiniteModuleRep k H) : X.V →ₗ[k] (X ⊗ B).V where
  toFun x := ((regularHomEquiv k H X).symm x ▷ B).hom.hom t
  map_add' x y := by rw [map_add, MonoidalPreadditive.add_whiskerRight]; rfl
  map_smul' r x := by rw [map_smul, MonoidalLinear.smul_whiskerRight]; rfl

private theorem orbitTensor_naturality (t : H ⊗[k] B.V) {X Y : FiniteModuleRep k H}
    (f : X ⟶ Y) (x : X.V) :
    orbitTensor k H B t Y (f.hom.hom x) = (f ▷ B).hom.hom (orbitTensor k H B t X x) := by
  have e : (regularHomEquiv k H Y).symm (f.hom.hom x) =
      (regularHomEquiv k H X).symm x ≫ f :=
    hom_ext (ModuleCat.hom_ext (X.eval_map Y f x).symm)
  change ((regularHomEquiv k H Y).symm (f.hom.hom x) ▷ B).hom.hom t = _
  rw [e, comp_whiskerRight]
  rfl

/-- Extend the orbit-map formula on `1 ⊗ x` equivariantly at each object. -/
def regularNatOfTensor (t : H ⊗[k] B.V) : tensorLeft L ⟶ tensorRight B where
  app X := (regularTensorHomEquiv k H X (X ⊗ B)).symm (orbitTensor k H B t X)
  naturality {X Y} f := by
    apply eq_of_regularTensor k H X (Y ⊗ B)
    intro x
    change ((regularTensorHomEquiv k H Y (Y ⊗ B)).symm _).hom.hom
        ((1 : H) ⊗ₜ[k] f.hom.hom x) =
      (f ▷ B).hom.hom (((regularTensorHomEquiv k H X (X ⊗ B)).symm _).hom.hom
        ((1 : H) ⊗ₜ[k] x))
    rw [regularTensorHomEquiv_symm_apply, regularTensorHomEquiv_symm_apply]
    exact orbitTensor_naturality k H B t f x

theorem regularNatOfTensor_apply (t : H ⊗[k] B.V) (X : FiniteModuleRep k H) (x : X.V) :
    ((regularNatOfTensor k H B t).app X).hom.hom ((1 : H) ⊗ₜ[k] x) =
      TensorProduct.map (X.eval x) LinearMap.id t :=
  regularTensorHomEquiv_symm_apply k H X (X ⊗ B) (orbitTensor k H B t X) x

/-- Naturality along the orbit map `h ↦ h • x` determines the component at `x`. -/
theorem regularNat_apply (α : tensorLeft L ⟶ tensorRight B) (X : FiniteModuleRep k H) (x : X.V) :
    (α.app X).hom.hom ((1 : H) ⊗ₜ[k] x) =
      TensorProduct.map (X.eval x) LinearMap.id ((α.app L).hom.hom ((1 : H) ⊗ₜ[k] (1 : H))) := by
  have e := congrArg (fun f : L ⊗ L ⟶ X ⊗ B => f.hom.hom ((1 : H) ⊗ₜ[k] (1 : H)))
    (α.naturality ((regularHomEquiv k H X).symm x))
  change (α.app X).hom.hom ((1 : H) ⊗ₜ[k] X.ρ 1 x) = _ at e
  rw [map_one, Module.End.one_apply] at e
  exact e

/-- The regular component at `1 ⊗ 1` gives the underlying tensor in EGNO §7.14. -/
def regularNatEquiv : (tensorLeft L ⟶ tensorRight B) ≃ₗ[k] H ⊗[k] B.V where
  toFun α := (α.app L).hom.hom ((1 : H) ⊗ₜ[k] (1 : H))
  invFun t := regularNatOfTensor k H B t
  left_inv α := by
    refine NatTrans.ext (funext fun X => eq_of_regularTensor k H X (X ⊗ B) fun x => ?_)
    exact (regularNatOfTensor_apply k H B _ X x).trans (regularNat_apply k H B α X x).symm
  right_inv t := by
    refine (regularNatOfTensor_apply k H B t L (1 : H)).trans ?_
    have e : (regular k H).eval (1 : H) = (LinearMap.id : H →ₗ[k] H) :=
      LinearMap.ext fun h => (mul_one (show H from h))
    rw [e, TensorProduct.map_id]
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem regularNatEquiv_apply (α : tensorLeft L ⟶ tensorRight B) :
    regularNatEquiv k H B α = (α.app L).hom.hom ((1 : H) ⊗ₜ[k] (1 : H)) := rfl

@[simp] theorem regularNatEquiv_symm_apply (t : H ⊗[k] B.V) (X : FiniteModuleRep k H) (x : X.V) :
    (((regularNatEquiv k H B).symm t).app X).hom.hom ((1 : H) ⊗ₜ[k] x) =
      TensorProduct.map (X.eval x) LinearMap.id t :=
  regularNatOfTensor_apply k H B t X x

theorem eq_of_regularNat {α β : tensorLeft L ⟶ tensorRight B}
    (he : (α.app L).hom.hom ((1 : H) ⊗ₜ[k] (1 : H)) =
      (β.app L).hom.hom ((1 : H) ⊗ₜ[k] (1 : H))) : α = β :=
  (regularNatEquiv k H B).injective he

end CatLib.QuantumDouble
