/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:16:34 +08:00
-/
import CatLib.HopfAlgebra.CoendExact
import CatLib.CategoryTheory.Abelian.SubobjectEquivalence

open CategoryTheory Limits CatLib MatrixCoefficient

universe u
variable {k : Type u} [Field k] {C : Type*} [Category* C] (F : C ⥤ ModuleCat.{u} k)
    [HasCoend (bifunctor F)] [∀ X, FiniteDimensional k (F.obj X)]

example [PreservesFiniteLimits F] : PreservesFiniteLimits (comparison F) := inferInstance
example [PreservesFiniteColimits F] : PreservesFiniteColimits (comparison F) := inferInstance

example [Abelian C] [F.Additive] [F.Faithful] [PreservesFiniteColimits F]
    (lift : LiftsSubobjects (comparison F)) : (comparison F).IsEquivalence :=
  isEquivalence_of_dominant_of_liftsSubobjects (comparison F) (comparison_dominant F) lift

#check comparison_preservesFiniteLimits
#check comparison_preservesFiniteColimits
#print axioms comparison_preservesFiniteLimits
#print axioms comparison_preservesFiniteColimits
