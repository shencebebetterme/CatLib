/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Exactness of functors and module categories in the semisimple case.
-/
public import Canon.Lemmas.SemisimpleAbelian.Indecomposable
public import Canon.Lemmas.TensorCat.Functor
public import Canon.Lemmas.TensorCat.VecGForgetAction
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

@[expose] public section
/-! # Semisimple categories: exactness for free -/

universe w v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

section Semisimple

variable (k : Type w) [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [IsLocallyFinite k C] [IsSemisimple C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  [Linear k D] [IsLocallyFinite k D] (F : C ⥤ D) [F.Additive]

include k in
/-- An additive functor from a semisimple locally finite category to a locally finite category
preserves finite limits. -/
theorem preservesFiniteLimits_of_isSemisimple_of_isLocallyFinite : PreservesFiniteLimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  subst ha
  exact preservesFiniteLimits_of_isSemisimple k F

include k in
/-- An additive functor from a semisimple locally finite category to a locally finite category
preserves finite colimits. -/
theorem preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite :
    PreservesFiniteColimits F := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := D)
  subst ha
  exact preservesFiniteColimits_of_isSemisimple k F

include k in
/-- Every object of a semisimple locally finite category is projective. -/
theorem projective_of_isSemisimple_of_isLocallyFinite (X : C) : Projective X := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  exact CategoryTheory.Semisimple.projective_of_isSemisimple
    (fun X => IsSemisimple.isSemisimpleObject X) X

end Semisimple

end TensorCat
