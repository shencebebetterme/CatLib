/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:15:19 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Limit
public import CatLib.CategoryTheory.Linear.ModuleObjects.Lift
public import CatLib.CategoryTheory.Abelian.ConservativeFunctor

/-! # Module objects in an abelian category and exactness of induced functors
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [Ring K] [Algebra k K]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [Linear k C] [Linear k D]

section
variable {A : Type*} [Category* A] [Abelian A] [Linear k A]

/-- The ground algebra may be noncommutative and of arbitrary size. -/
instance abelian : Abelian (ModuleObjects k K A) :=
  abelianOfConservativeFunctor (forget k K A)

end

variable (k K) (F : C ⥤ D) [F.Additive] [F.Linear k]

instance liftColimitsOfShape {J : Type*} [Category* J] [HasColimitsOfShape J C]
    [PreservesColimitsOfShape J F] : PreservesColimitsOfShape J (lift k K F) := by
  have : PreservesColimitsOfShape J (lift k K F ⋙ forget k K D) := by
    rw [lift_forget]
    infer_instance
  exact preservesColimitsOfShape_of_reflects_of_preserves _ (forget k K D)

instance liftLimitsOfShape {J : Type*} [Category* J] [HasLimitsOfShape J C]
    [PreservesLimitsOfShape J F] : PreservesLimitsOfShape J (lift k K F) := by
  have : PreservesLimitsOfShape J (lift k K F ⋙ forget k K D) := by
    rw [lift_forget]
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves _ (forget k K D)

instance liftRightExact [HasFiniteColimits C] [PreservesFiniteColimits F] :
    PreservesFiniteColimits (lift k K F) where
  preservesFiniteColimits _ := inferInstance

instance liftLeftExact [HasFiniteLimits C] [PreservesFiniteLimits F] :
    PreservesFiniteLimits (lift k K F) where
  preservesFiniteLimits _ := inferInstance

end CatLib.ModuleObjects
