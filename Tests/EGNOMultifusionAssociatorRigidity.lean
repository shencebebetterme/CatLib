/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:04:21 +08:00
-/
module

import CatLib.FusionCategory.Deformation.MultifusionAssociatorRigidity

open CategoryTheory CatLib.DavydovYetter

#check CatLib.InternalHochschild.tensorBoundary_twoWord
#check CatLib.InternalHochschild.tensorBoundary_threeWord
#check multifusion_range_d₂_eq_ker_d₃
#check multifusion_subsingleton_H3
#check AssociatorDeformation.multifusion_rigidity
#check FormalAssociator.multifusion_rigidity

universe u
example (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [CatLib.MultifusionCategory k C] (x : FormalAssociator C) :
    Nonempty (FormalAssociator.Gauge x (FormalAssociator.trivial C)) :=
  FormalAssociator.multifusion_rigidity k C x

#print axioms CatLib.InternalHochschild.tensorBoundary_twoWord
#print axioms CatLib.InternalHochschild.tensorBoundary_threeWord
#print axioms multifusion_subsingleton_H3
#print axioms FormalAssociator.multifusion_rigidity

example (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type (u+1)) [Category.{u} C] [CatLib.MultifusionCategory k C] (x : FormalMonoidal C) :
    Nonempty (x.Gauge (FormalMonoidal.trivial C)) :=
  FormalMonoidal.multifusion_rigidity k C x

example {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] (x : FormalAssociator C) :
    x.withUnit.toFormalAssociator = x := rfl

#print axioms FormalAssociator.withUnit
#print axioms FormalMonoidal.existsUnique_unit
#print axioms FormalMonoidal.gauge_iff
#print axioms FormalMonoidal.multifusion_rigidity
