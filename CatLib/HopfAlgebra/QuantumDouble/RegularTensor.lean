/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:13:29 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.RegularAction
public import CatLib.HopfAlgebra.FiniteModuleRep.InverseDual
public import CatLib.HopfAlgebra.FiniteAntipode
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear

/-! # Free tensor products with the regular representation

An intertwiner out of a tensor product with the regular representation
is specified by its values with the regular factor equal to one.
The two tensor adjunctions prove this without choosing bases.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open CategoryTheory MonoidalCategory FiniteModuleRep
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    (X Y : FiniteModuleRep k H)

local notation "L" => regular k H

/-- Evaluation on `1 ⊗ x` identifies intertwiners with arbitrary linear maps. -/
def regularTensorHomEquiv : (L ⊗ X ⟶ Y) ≃ₗ[k] (X.V →ₗ[k] Y.V) :=
  (tensorRightHomLinearEquiv k L X (dual X) Y).trans <|
    (regularHomEquiv k H (Y ⊗ dual X)).trans <|
      (TensorProduct.comm k Y.V (Module.Dual k X.V)).trans (dualTensorHomEquiv k X.V Y.V)

omit [FiniteDimensional k H] in
private theorem contractRight_apply (t : Y.V ⊗[k] Module.Dual k X.V) (x : X.V) :
    dualTensorHomEquiv k X.V Y.V (TensorProduct.comm k _ _ t) x =
      ((α_ Y (dual X) X).hom ≫ Y ◁ ε_ X (dual X) ≫ (ρ_ Y).hom).hom.hom (t ⊗ₜ[k] x) := by
  induction t using TensorProduct.inductionOn with
  | add t u ht hu =>
    rw [map_add, map_add, LinearMap.add_apply, TensorProduct.add_tmul, map_add, ht, hu]
  | tmul y φ => rfl

@[simp] theorem regularTensorHomEquiv_apply (f : L ⊗ X ⟶ Y) (x : X.V) :
    regularTensorHomEquiv k H X Y f x = f.hom.hom ((1 : H) ⊗ₜ[k] x) := by
  let E := tensorRightHomLinearEquiv k L X (dual X) Y
  obtain ⟨g, rfl⟩ := E.symm.surjective f
  change dualTensorHomEquiv k X.V Y.V (TensorProduct.comm k Y.V (Module.Dual k X.V)
    (regularHomEquiv k H _ (E (E.symm g)))) x = _
  rw [E.apply_symm_apply, regularHomEquiv_apply]
  exact contractRight_apply k H X Y (g.hom.hom (1 : H)) x

@[simp] theorem regularTensorHomEquiv_symm_apply (f : X.V →ₗ[k] Y.V) (x : X.V) :
    ((regularTensorHomEquiv k H X Y).symm f).hom.hom ((1 : H) ⊗ₜ[k] x) = f x := by
  rw [← regularTensorHomEquiv_apply, LinearEquiv.apply_symm_apply]

theorem eq_of_regularTensor {f g : L ⊗ X ⟶ Y}
    (he : ∀ x : X.V, f.hom.hom ((1 : H) ⊗ₜ[k] x) = g.hom.hom ((1 : H) ⊗ₜ[k] x)) :
    f = g := by
  apply (regularTensorHomEquiv k H X Y).injective
  exact LinearMap.ext fun x => by simpa only [regularTensorHomEquiv_apply] using he x

local notation "D" => inverseDual (finite_antipode_bijective k H) X

/-- Evaluation on `x ⊗ 1` uses the opposite tensor adjunction, available
since the antipode of a finite-dimensional Hopf algebra is bijective. -/
def tensorRegularHomEquiv : (X ⊗ L ⟶ Y) ≃ₗ[k] (X.V →ₗ[k] Y.V) :=
  letI := inverseExactPairing (finite_antipode_bijective k H) X
  (tensorLeftHomLinearEquiv k L D X Y).trans <|
    (regularHomEquiv k H (D ⊗ Y)).trans (dualTensorHomEquiv k X.V Y.V)

private theorem contractLeft_apply (t : Module.Dual k X.V ⊗[k] Y.V) (x : X.V) :
    letI := inverseExactPairing (finite_antipode_bijective k H) X
    dualTensorHomEquiv k X.V Y.V t x =
      ((α_ X D Y).inv ≫ ε_ D X ▷ Y ≫ (λ_ Y).hom).hom.hom (x ⊗ₜ[k] t) := by
  let := inverseExactPairing (finite_antipode_bijective k H) X
  induction t using TensorProduct.inductionOn with
  | add t u ht hu =>
    rw [map_add, LinearMap.add_apply, TensorProduct.tmul_add, map_add, ht, hu]
  | tmul φ y => rfl

@[simp] theorem tensorRegularHomEquiv_apply (f : X ⊗ L ⟶ Y) (x : X.V) :
    tensorRegularHomEquiv k H X Y f x = f.hom.hom (x ⊗ₜ[k] (1 : H)) := by
  let := inverseExactPairing (finite_antipode_bijective k H) X
  let E := tensorLeftHomLinearEquiv k L D X Y
  obtain ⟨g, rfl⟩ := E.symm.surjective f
  change dualTensorHomEquiv k X.V Y.V (regularHomEquiv k H _ (E (E.symm g))) x = _
  rw [E.apply_symm_apply, regularHomEquiv_apply]
  exact contractLeft_apply k H X Y (g.hom.hom (1 : H)) x

@[simp] theorem tensorRegularHomEquiv_symm_apply (f : X.V →ₗ[k] Y.V) (x : X.V) :
    ((tensorRegularHomEquiv k H X Y).symm f).hom.hom (x ⊗ₜ[k] (1 : H)) = f x := by
  rw [← tensorRegularHomEquiv_apply, LinearEquiv.apply_symm_apply]

theorem eq_of_tensorRegular {f g : X ⊗ L ⟶ Y}
    (he : ∀ x : X.V, f.hom.hom (x ⊗ₜ[k] (1 : H)) = g.hom.hom (x ⊗ₜ[k] (1 : H))) :
    f = g := by
  apply (tensorRegularHomEquiv k H X Y).injective
  exact LinearMap.ext fun x => by simpa only [tensorRegularHomEquiv_apply] using he x

end CatLib.QuantumDouble
