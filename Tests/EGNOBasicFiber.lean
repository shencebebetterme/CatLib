/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:29:44 +08:00
-/
import CatLib.CategoryTheory.Abelian.BasicFiber

open CategoryTheory CategoryTheory.Limits CatLib CatLib.FiniteAbelianCategory

universe u v w
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
    [Linear k C] [FiniteAbelianCategory k C]

example : Projective (basicGenerator k C) := inferInstance
example : IsSeparator (basicGenerator k C) := basicGenerator_isSeparator k C
example : (basicFiber k C).Additive := inferInstance
example : (basicFiber k C).Linear k := inferInstance
example : (basicFiber k C).Faithful := inferInstance
example : PreservesFiniteLimits (basicFiber k C) := inferInstance
example : PreservesFiniteColimits (basicFiber k C) := inferInstance
example : ∀ X, FiniteDimensional k ((basicFiber k C).obj X) := inferInstance

example (hs : IsSplit k C) : ∀ (X : C) [Simple X], Module.finrank k ((basicFiber k C).obj X) = 1 :=
  finrank_basicFiber_obj_simple k hs

example : EssentiallySmall.{v} C := FiniteAbelianCategory.essentiallySmall k C

#check basicFiber
#check finrank_basicFiber_obj_simple
#print axioms basicGenerator_isSeparator
#print axioms basicFiber_faithful
#print axioms basicFiber_preservesFiniteLimits
#print axioms basicFiber_preservesFiniteColimits
#print axioms finrank_basicFiber_obj_simple
#print axioms FiniteAbelianCategory.essentiallySmall
