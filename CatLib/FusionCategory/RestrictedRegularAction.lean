/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:40:34 +08:00
-/
module

public import CatLib.TensorCategory.Braided.Fusion
public import CatLib.TensorCategory.Module.RestrictAction
public import CatLib.TensorCategory.Module.DualExactAction
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # Restricting the regular module structure along a tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
variable (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
variable [MultifusionCategory k C] [MultifusionCategory k D]

/-- Restricting the regular action of a multifusion target along an additive
linear tensor functor gives a linear module category. -/
theorem tensorFunctor_restrictedRegularLinear (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal] :
    letI := RestrictAction.action F D
    LinearModuleCategory C D k := by
  let (X : C) := projective_of_semisimple (IsMultifusionCategory.semisimple k) X
  obtain ⟨hF,hF'⟩ := exact_of_all_projective F
  let := regularLinearModuleCategory k (C := D)
  let := RestrictAction.action F D
  exact {
    additive_left X := inferInstanceAs (actionLeft D (F.obj X)).Additive
    linear_left X := inferInstanceAs ((actionLeft D (F.obj X)).Linear k)
    linear_right m := inferInstanceAs ((F ⋙ actionRight D m).Linear k)
    leftExact_right m := inferInstanceAs (PreservesFiniteLimits (F ⋙ actionRight D m))
    rightExact_right m := inferInstanceAs (PreservesFiniteColimits (F ⋙ actionRight D m)) }

end CatLib
