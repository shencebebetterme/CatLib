/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:23:20 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.ExtendedTensor
public import Mathlib.LinearAlgebra.TensorProduct.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Matrices in scalar-extended bases -/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka.FieldExtension

open CategoryTheory MonoidalCategory Module Functor.LaxMonoidal
open scoped TensorProduct Kronecker
set_option backward.isDefEq.respectTransparency false
universe u
variable {K L : Type u} [Field K] [Field L] (σ : K →+* L)
    {V W : ModuleCat.{u} K} {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (b : Basis m K V) (c : Basis n K W)

/-- Extend a basis along a specified field embedding. -/
def basis : Basis m L ((ModuleCat.extendScalars σ).obj V) := by
  let := σ.toAlgebra
  exact b.baseChange L

omit [Fintype m] [DecidableEq m] in
@[simp] theorem basis_apply (i : m) : basis σ b i = vector σ V (b i) := by
  let := σ.toAlgebra
  exact b.baseChange_apply L i

omit [Fintype m] [DecidableEq m] in
theorem basis_repr (x : V) (i : m) :
    (basis σ b).repr (vector σ V x) i = σ (b.repr x i) := by
  let := σ.toAlgebra
  exact (b.baseChange_repr_tmul L (1 : L) x i).trans (mul_one _)

omit [DecidableEq n] in
theorem map_matrix (f : V ⟶ W) :
    LinearMap.toMatrix (basis σ b) (basis σ c) ((ModuleCat.extendScalars σ).map f).hom =
      (LinearMap.toMatrix b c f.hom).map σ := by
  ext i j
  rw [LinearMap.toMatrix_apply,basis_apply,Matrix.map_apply,LinearMap.toMatrix_apply]
  exact basis_repr σ c (f (b j)) i

/-- The invertible matrix comparing two extended bases. -/
def comparisonMatrix (τ : K →+* L)
    (e : (ModuleCat.extendScalars σ).obj V ≅ (ModuleCat.extendScalars τ).obj V) :
    Matrix.GeneralLinearGroup m L where
  val := LinearMap.toMatrix (basis σ b) (basis τ b) e.hom.hom
  inv := LinearMap.toMatrix (basis τ b) (basis σ b) e.inv.hom
  val_inv := by rw [← LinearMap.toMatrix_comp,← ModuleCat.hom_comp,e.inv_hom_id]; simp
  inv_val := by rw [← LinearMap.toMatrix_comp,← ModuleCat.hom_comp,e.hom_inv_id]; simp

variable {C : Type*} [Category* C] [MonoidalCategory C] (F : C ⥤ ModuleCat.{u} K)
    [F.Monoidal]

omit [DecidableEq n] in
theorem unit_matrix (w : Basis n K (F.obj (𝟙_ C))) :
    LinearMap.toMatrix (Basis.singleton Unit L) (basis σ w)
      (ε (F ⋙ ModuleCat.extendScalars σ)).hom =
        (LinearMap.toMatrix (Basis.singleton Unit K) w (ε F).hom).map σ := by
  ext i j
  rw [LinearMap.toMatrix_apply, Basis.singleton_apply,Matrix.map_apply,
    LinearMap.toMatrix_apply,Basis.singleton_apply]
  exact basis_repr σ w (ε F 1) i

theorem tensor_matrix {r : Type*} [Fintype r] (X Y : C) (x : Basis m K (F.obj X))
    (y : Basis n K (F.obj Y)) (z : Basis r K (F.obj (X ⊗ Y))) :
    LinearMap.toMatrix ((basis σ x).tensorProduct (basis σ y)) (basis σ z)
      (μ (F ⋙ ModuleCat.extendScalars σ) X Y).hom =
        (LinearMap.toMatrix (x.tensorProduct y) z (μ F X Y).hom).map σ := by
  ext i ⟨j,l⟩
  rw [LinearMap.toMatrix_apply,Basis.tensorProduct_apply,basis_apply,basis_apply,
    Matrix.map_apply,LinearMap.toMatrix_apply,Basis.tensorProduct_apply]
  erw [tensor_vector σ F X Y (x j) (y l)]
  exact basis_repr σ z _ i

end CatLib.Tannaka.FieldExtension
