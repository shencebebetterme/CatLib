/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:49:59 +08:00
-/
module

public import CatLib.CategoryTheory.Semisimple.Closure
public import CatLib.CategoryTheory.Semisimple.SimpleSubobjects
public import Mathlib.Algebra.Category.ModuleCat.Algebra
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Independent coordinates and epimorphisms onto sums of a simple object

A proper subobject of an isotypic semisimple object is annihilated by
a nonzero row of scalars. In particular, a vector with coordinates
independent over the original field cannot lie in such a subobject,
even when evaluated by a functor taking values over a larger field.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
universe v u w
namespace MatrixCoefficient
attribute [local instance] Abelian.hasFiniteBiproducts
open Preadditive

variable (k : Type*) [Field k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
    [LocallyFinite k C] [IsAlgClosed k] {T X : C} [Simple T] {n : ℕ}
local notation "B" => (fun _ : Fin n => T)

include k in
/-- A nonzero cokernel yields a nonzero scalar row killing the image. -/
theorem epi_of_independent_projections (f : X ⟶ ⨁ B)
    (h : LinearIndependent k (fun i => f ≫ biproduct.π B i)) : Epi f := by
  classical
  apply Preadditive.epi_of_cokernel_zero
  apply biproduct.hom_ext'
  intro j
  rw [comp_zero]
  by_contra ne
  have ss := (IsFiniteSemisimple.of_simples B (fun _ => inferInstance)).quotient
    (cokernel.π f) (LocallyFinite.finite_length (k := k) _)
  obtain ⟨t,ht⟩ := ss.1.simple_map_retract ne
  let g := cokernel.π f ≫ t
  choose a ha using fun i => endomorphism_simple_eq_smul_id k (biproduct.ι B i ≫ g)
  have z : ∑ i, a i • (f ≫ biproduct.π B i) = 0 := by
    calc
      _ = ∑ i, f ≫ biproduct.π B i ≫ (a i • 𝟙 T) := by
        simp [Linear.comp_smul]
      _ = f ≫ (∑ i, biproduct.π B i ≫ biproduct.ι B i) ≫ g := by
        simp only [ha, sum_comp, comp_sum, Category.assoc]
      _ = 0 := by simp [biproduct.total,g]
  have e := Fintype.linearIndependent_iff.mp h a z j
  have ez := ha j
  rw [e,zero_smul] at ez
  exact id_nonzero T (ht.symm.trans ((Category.assoc _ _ _).trans ez.symm))

variable {K : Type w} [Field K] [Algebra k K] (F : C ⥤ ModuleCat.{w} K)
    [F.Additive] [F.Linear k]

omit [LocallyFinite k C] [IsAlgClosed k] [Simple T] in
/-- A coefficient of the functor as a functional over the source field. -/
def evaluateSimple (z : F.obj X) (φ : Module.Dual K (F.obj T)) : (X ⟶ T) →ₗ[k] K where
  toFun f := φ ((F.map f).hom z)
  map_add' f g := by rw [F.map_add,ModuleCat.hom_add,LinearMap.add_apply,map_add]
  map_smul' r f := by
    rw [F.map_smul, RingHom.id_apply, ← IsScalarTower.algebraMap_smul K r (φ _)]
    exact map_smul φ (algebraMap k K r) _

/-- It suffices to test independence on a single vector and covector. -/
theorem epi_of_independent_coords (f : X ⟶ ⨁ B) (z : F.obj X)
    (φ : Module.Dual K (F.obj T))
    (h : LinearIndependent k (fun i => φ ((F.map (f ≫ biproduct.π B i)).hom z))) :
    Epi f := by
  apply epi_of_independent_projections k
  exact LinearIndependent.of_comp (evaluateSimple k F z φ) h

end MatrixCoefficient
end CatLib
