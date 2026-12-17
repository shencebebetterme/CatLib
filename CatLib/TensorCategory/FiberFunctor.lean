/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:26 +08:00
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! # Fiber functors and quasi-fiber structures -/

@[expose] public section

namespace CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

universe u
variable (k : Type u) [Field k] [Abelian C] [Linear k C]

/-- The common requirements on a fiber functor `F` are exactness, faithfulness,
linearity and finite-dimensional values. The target is the ambient category of
modules, with finite dimensionality recorded object by object. -/
structure IsFiberFunctorBase (F : C ⥤ ModuleCat.{u} k) : Prop where
  faithful : F.Faithful
  linear : F.Linear k
  preservesFiniteLimits : PreservesFiniteLimits F
  preservesFiniteColimits : PreservesFiniteColimits F
  finite : ∀ X, FiniteDimensional k (F.obj X)

/-- A quasi-fiber structure consists of a unit comparison and a natural tensor
comparison on `F`. Definition 5.1.1 imposes no associativity axiom on the latter. -/
structure QuasiFiberStructure (F : C ⥤ ModuleCat.{u} k) where
  base : IsFiberFunctorBase k F
  unitIso : 𝟙_ (ModuleCat k) ≅ F.obj (𝟙_ C)
  tensorIso : (F.prod F ⋙ tensor (ModuleCat k)) ≅ (tensor C ⋙ F)

/-- With Mathlib's strong monoidal structure on `F`, the remaining conditions in
Definition 5.1.1 are precisely those of `IsFiberFunctorBase`. -/
abbrev IsFiberFunctor (F : C ⥤ ModuleCat.{u} k) [F.Monoidal] : Prop :=
  IsFiberFunctorBase k F

end CatLib
