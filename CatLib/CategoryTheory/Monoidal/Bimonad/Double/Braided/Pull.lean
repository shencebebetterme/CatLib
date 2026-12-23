/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:44:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.Restriction
public import CatLib.CategoryTheory.Monoidal.BraidingEquivalence

/-! # R-matrices along bimonad isomorphisms -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
open Functor.LaxMonoidal
namespace Comparison
variable {T S : Monad C} [IsBimonad T] [IsBimonad S] (e : Comparison T S) (r : RMatrix T)

@[instance_reducible]
def pullBraiding : BraidedCategory S.Algebra :=
  letI := r.braiding
  BraidedCategory.ofFullyFaithful e.restrict

@[instance_reducible]
def pull_braided :
    letI := r.braiding
    letI := e.pullBraiding r
    e.restrict.Braided :=
  letI := r.braiding
  TensorGenerators.pullBraided e.restrict

theorem pull_crossing (M N : S.Algebra) :
    ((e.pullBraiding r).braiding M N).hom.f =
    r.R.app M.A N.A ≫ ((e.i.hom.app N.A ≫ N.a) ⊗ₘ (e.i.hom.app M.A ≫ M.a)) := by
  let := r.braiding
  let := e.pullBraiding r
  let := e.pull_braided r
  have h := congrArg Monad.Algebra.Hom.f
    (Functor.LaxBraided.braided (F := e.restrict) M N)
  change 𝟙 _ ≫ ((e.pullBraiding r).braiding M N).hom.f =
    (r.R.app M.A N.A ≫ ((e.i.hom.app N.A ≫ N.a) ⊗ₘ (e.i.hom.app M.A ≫ M.a))) ≫ 𝟙 _ at h
  rw [id_comp,comp_id] at h
  exact h

theorem pull_matrix (X Y : C) :
    (RMatrix.ofBraiding (e.pullBraiding r)).R.app X Y =
    r.R.app X Y ≫ (e.i.hom.app Y ⊗ₘ e.i.hom.app X) := by
  change (S.η.app X ⊗ₘ S.η.app Y) ≫
    ((e.pullBraiding r).braiding (S.free.obj X) (S.free.obj Y)).hom.f = _
  rw [pull_crossing]
  have unit (U : C) : T.map (S.η.app U) ≫ e.i.hom.app (S.obj U) ≫ S.μ.app U =
      e.i.hom.app U := by
    erw [← assoc,e.i.hom.naturality,assoc,S.right_unit,comp_id]
    rfl
  erw [r.R.natural_assoc (S.η.app X) (S.η.app Y),tensorHom_comp_tensorHom,unit,unit]
  rfl

end Comparison

theorem transported_eq {D : Type*} [Category* D] [MonoidalCategory D]
    [BraidedCategory C] [b : BraidedCategory D] (e : C ≌ D) [e.functor.Braided] :
    transported e = b := by
  let := inverseBraided e
  suffices h : (transported e).braiding = b.braiding by
    generalize transported e = a at *
    cases a
    cases b
    congr
  funext X Y
  apply Iso.ext
  apply e.inverse.map_injective
  simp +instances [transported,BraidedCategory.ofFullyFaithful,BraidedCategory.ofFaithful,
    Functor.map_braiding]

end CatLib.Bimonad
