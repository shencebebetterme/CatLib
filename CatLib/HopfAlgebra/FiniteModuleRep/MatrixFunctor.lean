/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:36:57 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Tensoring with the defining module of a matrix algebra

The spaces in `FiniteModuleRep` live in the universe of the field. The
chosen coordinate model allows the defining space `W` to live in any
universe. All operations are stated intrinsically through the comparison
with `V ⊗ W`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep

open CategoryTheory
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false
universe u v

variable (k : Type u) (W : Type v) [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W]

namespace MatrixMorita

/-- A small model of `V ⊗ W`, with the tautological action on the second factor. -/
def obj (V : FGModuleCat.{u} k) : FiniteModuleRep k (Module.End k W) where
  V := ModuleCat.of k (Fin (Module.finrank k (V ⊗[k] W)) → k)
  ρ := ((Module.finBasis k (V ⊗[k] W)).equivFun.conjAlgEquiv k).toAlgHom.comp
    (Module.End.lTensorAlgHom k W V)

/-- Remove the coordinate choice. -/
def tensorEquiv (V : FGModuleCat.{u} k) : (obj k W V).V ≃ₗ[k] V ⊗[k] W :=
  (Module.finBasis k (V ⊗[k] W)).equivFun.symm

theorem action (V : FGModuleCat.{u} k) (a : Module.End k W) (z : (obj k W V).V) :
    tensorEquiv k W V ((obj k W V).ρ a z) = a.lTensor V (tensorEquiv k W V z) :=
  (tensorEquiv k W V).apply_symm_apply _

/-- A linear map of multiplicity spaces acts on the first factor. -/
def map {V U : FGModuleCat.{u} k} (f : V ⟶ U) : obj k W V ⟶ obj k W U where
  hom := ModuleCat.ofHom ((tensorEquiv k W U).symm.toLinearMap ∘ₗ
    f.hom.hom.rTensor W ∘ₗ (tensorEquiv k W V).toLinearMap)
  comm a z := by
    apply (tensorEquiv k W U).injective
    rw [action]
    let e := tensorEquiv k W U
    change e (e.symm (f.hom.hom.rTensor W (tensorEquiv k W V ((obj k W V).ρ a z)))) =
      a.lTensor U (e (e.symm (f.hom.hom.rTensor W (tensorEquiv k W V z))))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, action]
    have eq : f.hom.hom.rTensor W ∘ₗ a.lTensor V =
        a.lTensor U ∘ₗ f.hom.hom.rTensor W := TensorProduct.ext' fun _ _ => rfl
    exact DFunLike.congr_fun eq (tensorEquiv k W V z)

theorem map_apply {V U : FGModuleCat.{u} k} (f : V ⟶ U) (z : (obj k W V).V) :
    tensorEquiv k W U ((map k W f).hom.hom z) =
      f.hom.hom.rTensor W (tensorEquiv k W V z) :=
  (tensorEquiv k W U).apply_symm_apply _

end MatrixMorita

open MatrixMorita

/-- The defining-module functor in matrix Morita theory (EGNO 7.10.7(i)). -/
def matrixFunctor : FGModuleCat.{u} k ⥤ FiniteModuleRep k (Module.End k W) where
  obj := MatrixMorita.obj k W
  map := MatrixMorita.map k W
  map_id V := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply (tensorEquiv k W V).injective
    rw [map_apply]
    exact LinearMap.rTensor_id_apply W V _
  map_comp {V U T} f g := by
    apply hom_ext
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    apply (tensorEquiv k W T).injective
    change tensorEquiv k W T ((MatrixMorita.map k W (f ≫ g)).hom.hom z) =
      tensorEquiv k W T ((MatrixMorita.map k W g).hom.hom ((MatrixMorita.map k W f).hom.hom z))
    rw [map_apply, map_apply, map_apply]
    exact LinearMap.rTensor_comp_apply W g.hom.hom f.hom.hom (tensorEquiv k W V z)

/-- The underlying vector space of the matrix representation is `V ⊗ W`. -/
abbrev matrixTensorEquiv (V : FGModuleCat.{u} k) :
    ((matrixFunctor k W).obj V).V ≃ₗ[k] V ⊗[k] W := tensorEquiv k W V

theorem matrixFunctor_ρ (V : FGModuleCat.{u} k) (a : Module.End k W)
    (z : ((matrixFunctor k W).obj V).V) :
    matrixTensorEquiv k W V (((matrixFunctor k W).obj V).ρ a z) =
      a.lTensor V (matrixTensorEquiv k W V z) := action k W V a z

@[simp] theorem matrixFunctor_ρ_tmul (V : FGModuleCat.{u} k) (a : Module.End k W)
    (x : V) (w : W) :
    ((matrixFunctor k W).obj V).ρ a ((matrixTensorEquiv k W V).symm (x ⊗ₜ[k] w)) =
      (matrixTensorEquiv k W V).symm (x ⊗ₜ[k] a w) := by
  apply (matrixTensorEquiv k W V).injective
  rw [matrixFunctor_ρ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearMap.lTensor_tmul]

theorem matrixFunctor_map {V U : FGModuleCat.{u} k} (f : V ⟶ U)
    (z : ((matrixFunctor k W).obj V).V) :
    matrixTensorEquiv k W U (((matrixFunctor k W).map f).hom.hom z) =
      f.hom.hom.rTensor W (matrixTensorEquiv k W V z) := map_apply k W f z

@[simp] theorem matrixFunctor_map_tmul {V U : FGModuleCat.{u} k} (f : V ⟶ U)
    (x : V) (w : W) :
    ((matrixFunctor k W).map f).hom.hom ((matrixTensorEquiv k W V).symm (x ⊗ₜ[k] w)) =
      (matrixTensorEquiv k W U).symm (f.hom.hom x ⊗ₜ[k] w) := by
  apply (matrixTensorEquiv k W U).injective
  rw [matrixFunctor_map, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    LinearMap.rTensor_tmul]

end CatLib.FiniteModuleRep
