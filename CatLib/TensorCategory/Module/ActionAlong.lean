/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:39:39 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModuleConjugation

/-! # Transport of a linear action along an equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.LinearAction
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction
attribute [local instance] endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [MonoidalCategory C]
    {U R : Type*} [Category* U] [Category* R] [MonoidalLeftAction C R]
    (e : U ≌ R)

/-- Pull an action back along an equivalence of underlying categories. -/
@[instance_reducible] def along : MonoidalLeftAction C U :=
  actionOfMonoidalFunctorToEndofunctorMop (curriedActionMop C R ⋙ conjugate e.symm)

/-- The original action is recovered by the counit. -/
def alongIso (X : C) (u : U) :
    letI := along C e
    e.functor.obj (X ⊙ₗ u) ≅ X ⊙ₗ e.functor.obj u :=
  e.counitIso.app _

variable (k : Type*) [Field k] [Abelian C] [Linear k C]
    [Abelian U] [Linear k U] [LocallyFinite k U]
    [Abelian R] [Linear k R] [LinearModuleCategory C R k] [e.functor.Linear k]

/-- Both linearities and exactness in the acting variable survive transport. -/
theorem linearAlong : letI := along C e; LinearModuleCategory C U k := by
  let := along C e
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  let : e.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let : e.inverse.Linear k := CategoryTheory.Equivalence.inverseLinear k e
  exact {
    additive_left X := inferInstanceAs (e.functor ⋙ actionLeft R X ⋙ e.inverse).Additive
    linear_left X := inferInstanceAs ((e.functor ⋙ actionLeft R X ⋙ e.inverse).Linear k)
    linear_right u := inferInstanceAs ((actionRight C (e.functor.obj u) ⋙ e.inverse).Linear k)
    leftExact_right u := inferInstanceAs
      (PreservesFiniteLimits (actionRight C (e.functor.obj u) ⋙ e.inverse))
    rightExact_right u := inferInstanceAs
      (PreservesFiniteColimits (actionRight C (e.functor.obj u) ⋙ e.inverse)) }

end CatLib.LinearAction
