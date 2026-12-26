/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Restriction of module categories and of their dual categories along a monoidal functor.
-/
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.TensorCategory.ModuleCategory
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Action.End
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

@[expose] public section
/-! # Restricting a module category along a monoidal functor -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

/-- The category `M`, on which a monoidal category `C` acts, regarded as a category on which
`C'` acts through a monoidal functor `F : C' ⥤ C`. -/
@[nolint unusedArguments]
def RestrictAlong {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C]
    (_F : C' ⥤ C) (M : Type u₃) : Type u₃ := M

namespace RestrictAlong

section Synonym

variable {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : C' ⥤ C} {M : Type u₃} [Category.{v₃} M]

instance category : Category.{v₃} (RestrictAlong F M) := inferInstanceAs (Category.{v₃} M)

/-- The action of `C` on `M`, on the synonym. It is an instance in this file only: elsewhere
the synonym carries the action of `C'` alone. -/
@[instance_reducible]
def action [MonoidalLeftAction C M] : MonoidalLeftAction C (RestrictAlong F M) :=
  inferInstanceAs (MonoidalLeftAction C M)

end Synonym

attribute [local instance] action

section Action

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : C' ⥤ C} [F.Monoidal]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction C M]

attribute [local instance] endofunctorMonoidalCategory in
/-- The action of `C'` on `M` through `F`: `c ⊙ₗ m = F.obj c ⊙ₗ m`. -/
instance restrictAction : MonoidalLeftAction C' (RestrictAlong F M) :=
  actionOfMonoidalFunctorToEndofunctorMop (F ⋙ curriedActionMop C (RestrictAlong F M))

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable (c d : C') (m : RestrictAlong F M)

theorem actionHomLeft_eq {c d : C'} (f : c ⟶ d) (m : RestrictAlong F M) :
    f ⊵ₗ m = F.map f ⊵ₗ m := rfl

end Action

section Linear

variable {k : Type w} [Field k] {C' : Type u₁} [Category.{v₁} C'] {C : Type u₂} [Category.{v₂} C]
  {F : C' ⥤ C} {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]

instance preadditive : Preadditive (RestrictAlong F M) := inferInstanceAs (Preadditive M)

instance linear : Linear k (RestrictAlong F M) := inferInstanceAs (Linear k M)

end Linear

/-- The action of `C` on the synonym is bilinear on morphisms, as it is on `M`. -/
theorem actionLinear {k : Type w} [Field k] {C' : Type u₁} [Category.{v₁} C']
    {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    {F : C' ⥤ C} [ActionLinear k C M] : ActionLinear k C (RestrictAlong F M) :=
  inferInstanceAs (ActionLinear k C M)

attribute [local instance] actionLinear

section Exact

variable {k : Type w} [Field k]
  {C' : Type u₁} [Category.{v₁} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  {F : C' ⥤ C} [F.Monoidal]

instance restrictActionLinear [F.Additive] [F.Linear k] [ActionLinear k C M] :
    ActionLinear k C' (RestrictAlong F M) where
  add_actionHomLeft f g m := by
    rw [actionHomLeft_eq, F.map_add, ActionLinear.add_actionHomLeft (k := k)]
    rfl
  actionHomRight_add c _ _ f g := ActionLinear.actionHomRight_add (k := k) (F.obj c) f g
  smul_actionHomLeft r _ _ f m := by
    rw [actionHomLeft_eq, F.map_smul, ActionLinear.smul_actionHomLeft]
    rfl
  actionHomRight_smul r c _ _ f := ActionLinear.actionHomRight_smul r (F.obj c) f

end Exact

end RestrictAlong

end CatLib.TensorCategory
