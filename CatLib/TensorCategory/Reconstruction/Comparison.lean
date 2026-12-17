/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:22:21 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-! # The comparison functor for reconstruction (EGNO 5.2.3)

A natural endomorphism of a vector-space functor acts on each fiber.
Naturality says precisely that the maps of the functor intertwine these actions.
This construction uses neither exactness nor a tensor structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd

open CategoryTheory

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{w} k)

/-- The left action of the endomorphism algebra on a fiber. -/
def evaluationAction (X : C) : End F →ₐ[k] Module.End k (F.obj X) where
  toFun a := (a.asHom.app X).hom
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rfl

variable [∀ X, FiniteDimensional k (F.obj X)]

/-- Send each object to its fiber with the evaluation action of `End F`. -/
def comparison : C ⥤ FiniteModuleRep k (End F) where
  obj X := { V := F.obj X, ρ := evaluationAction k F X }
  map {X Y} f := {
    hom := F.map f
    comm := fun a x =>
      congrArg (fun p : F.obj X ⟶ F.obj Y => p.hom x) (a.asHom.naturality f).symm }
  map_id _ := FiniteModuleRep.hom_ext (F.map_id _)
  map_comp _ _ := FiniteModuleRep.hom_ext (F.map_comp _ _)

@[simp] theorem comparison_obj_V (X : C) : ((comparison k F).obj X).V = F.obj X := rfl

@[simp] theorem comparison_obj_ρ (X : C) (a : End F) :
    ((comparison k F).obj X).ρ a = (a.asHom.app X).hom := rfl

@[simp] theorem comparison_map_hom {X Y : C} (f : X ⟶ Y) :
    ((comparison k F).map f).hom = F.map f := rfl

/-- The comparison strictly lifts the original functor. -/
@[simp] theorem comparison_forget :
    comparison k F ⋙ FiniteModuleRep.forget k (End F) = F := rfl

instance comparison_faithful [F.Faithful] : (comparison k F).Faithful where
  map_injective {X Y} {_ _} h :=
    F.map_injective (congrArg (fun t : (comparison k F).obj X ⟶ (comparison k F).obj Y =>
      t.hom) h)

instance comparison_additive [Preadditive C] [F.Additive] : (comparison k F).Additive where
  map_add := by intros; exact FiniteModuleRep.hom_ext F.map_add

instance comparison_linear [Preadditive C] [Linear k C] [F.Additive] [F.Linear k] :
    (comparison k F).Linear k where
  map_smul f r := FiniteModuleRep.hom_ext (F.map_smul r f)

end CatLib.FiberEnd
