/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:02:25 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Algebra.Rigid

/-! # Multifusion categories as algebra objects in 2Vect

Every multifusion category over an algebraically closed field gives a
2Vect algebra. Its binary and nullary operations recover the given tensor
and unit. This construction only uses finite semisimplicity and bilinearity,
so it makes no assertion of separability.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory

universe u
variable (k : Type u) [Field k] [IsAlgClosed k]
  (C : Type (u+1)) [Category.{u} C] [MultifusionCategory k C]

/-- Retain the actual tensor bifunctor of a multifusion category. -/
def LinearMonoidal.ofMultifusion : LinearMonoidal k where
  base := TwoVect.ofMultifusion k C
  monoidal := inferInstanceAs (MonoidalCategory C)
  preadditive := inferInstanceAs (MonoidalPreadditive C)
  linear := inferInstanceAs (MonoidalLinear k C)

/-- A multifusion category with its Deligne multiplication and unit. -/
def AlgebraObject.ofMultifusion : AlgebraObject k :=
  (LinearMonoidal.ofMultifusion k C).toAlgebra

/-- The induced algebra has duals with respect to the reconstructed
product. The comparison transports the original duals and pairings. -/
@[instance_reducible] def AlgebraObject.ofMultifusionRigid :
    RigidCategory (ofMultifusion k C).toMonoidal.base.carrier := by
  letI : RigidCategory (LinearMonoidal.ofMultifusion k C).base.carrier :=
    inferInstanceAs (RigidCategory C)
  exact (LinearMonoidal.ofMultifusion k C).roundTrip.rigid

/-- The algebra multiplication on the exterior product of two objects
is their tensor product in the original category. -/
def AlgebraObject.ofMultifusionMul (x y : C) :
    (ofMultifusion k C).algebra.mul.obj.obj
      ((deligne (TwoVect.ofMultifusion k C) (TwoVect.ofMultifusion k C)).tensor.obj.obj (x,y))
      ≅ (x ⊗ y : C) :=
  (liftedMulIso (LinearMonoidal.ofMultifusion k C).base).app (x,y)

/-- The unit 1-cell at the line recovers the original tensor unit. -/
def AlgebraObject.ofMultifusionUnit :
    onLine (ofMultifusion k C).algebra.unit ≅ 𝟙_ C :=
  liftedUnitIso (LinearMonoidal.ofMultifusion k C).base

end CatLib.TwoCategory.TwoVect
