/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:46:41 +08:00
-/
module

public import CatLib.TensorCategory.Unitary.ModuleFunctor
public import Mathlib.CategoryTheory.Functor.Currying

/-! # Evaluation of unitary module functors -/

@[expose] public section
namespace CatLib.Unitary.Modules
open CategoryTheory MonoidalCategory MonoidalLeftAction
variable (C : Type*) {M : Type*} (N : Type*) [Category* C] [Category* M] [Category* N]
  [MonoidalCategory C] [DaggerCategory M] [DaggerCategory N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- Apply a unitary module functor to a fixed module object. -/
def evaluate (m : M) : (unitaryFunctor C M N).FullSubcategory ⥤ N :=
  (unitaryFunctor C M N).ι ⋙ ModuleFunctor.forget ⋙ (CategoryTheory.evaluation M N).obj m

theorem evaluate_dagger [DaggerCategory C] [DaggerAction C N] (m : M) : PreservesDagger (evaluate C N m) :=
  fun _ => rfl

variable [Preadditive N] [∀ X : C, (actionLeft N X).Additive]

instance (m : M) : (evaluate C N m).Additive where
  map_add := by intros; rfl

instance (k : Type*) [Semiring k] [Linear k N] [∀ X : C, (actionLeft N X).Linear k] (m : M) :
    (evaluate C N m).Linear k where
  map_smul _ _ := rfl

end CatLib.Unitary.Modules
