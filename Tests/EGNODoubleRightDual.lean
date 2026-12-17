/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:05:19 +08:00
-/
import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-! EGNO 4.2.10. All checks start with only Mathlib right duals. -/

open CatLib CategoryTheory MonoidalCategory Limits

universe u v w

section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

example {X Y : C} [HasRightDual X] [HasRightDual Y] (f : X ⟶ Y) :
    rightAdjointMateEquiv X Y f = fᘁ := rightAdjointMateEquiv_apply f

variable [RightRigidCategory C]

example : (doubleDual C).Full := inferInstance
example : (doubleDual C).Faithful := inferInstance

noncomputable example [(doubleDual C).EssSurj] : LeftRigidCategory C :=
  leftRigidCategoryOfDoubleDualEssSurj C

example [Preadditive C] [MonoidalPreadditive C] : (doubleDual C).Additive := inferInstance

end

section
variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C] [RightRigidCategory C]
include k

example : PreservesFiniteColimits (doubleDual C) := doubleDual_preservesFiniteColimits k C
example : PreservesFiniteLimits (doubleDual C) := doubleDual_preservesFiniteLimits k C
example (S : ShortComplex C) (hs : S.ShortExact) : (S.map (doubleDual C)).ShortExact :=
  doubleDual_shortExact k C S hs

end

#print axioms rightAdjointMateEquiv_apply
#print axioms doubleDualFullyFaithful
#print axioms FusionCenter.doubleDual_additive
#print axioms doubleDual_shortExact
#print axioms doubleDual_preservesFiniteLimits
#print axioms doubleDual_preservesFiniteColimits
#print axioms leftRigidCategoryOfDoubleDualEssSurj
