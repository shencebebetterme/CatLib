/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:56:35 +08:00
-/
module

public import CatLib.TensorCategory.Center.Schauenburg.Equivalence
public import CatLib.FusionCategory.Center.ColimitCreation

/-! # Schauenburg’s theorem for arbitrary commutative algebras in the center

Schauenburg, [*The monoidal center construction and bimodules*](https://doi.org/10.1016/S0022-4049(00)00040-2),
§4. The only base hypotheses are cocompleteness for small diagrams and
separate cocontinuity of tensoring. The construction does not use a
braiding on the base or duals of its objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.Schauenburg
open CategoryTheory Category MonoidalCategory Limits MonObj
open scoped CentralMonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The underlying object with the original unit and product as its algebra
structure. Keeping the half-braiding in the parameter allows distinct
central lifts on the same object. -/
def carrier (A : Center C) : C := A.1

variable (A : Center C) [MonObj A]

instance : MonObj (carrier A) where
  one := η[A].f
  mul := μ[A].f
  one_mul := congrArg Center.Hom.f (MonObj.one_mul A)
  mul_one := congrArg Center.Hom.f (MonObj.mul_one A)
  mul_assoc := congrArg Center.Hom.f (MonObj.mul_assoc A)

variable [IsCommMonObj A]

instance : CentralMonObj (carrier A) where
  half := A.2
  one := η[A].comm
  mul := μ[A].comm
  comm := congrArg Center.Hom.f (IsCommMonObj.mul_comm A)

theorem lift_carrier : CentralLocal.liftAlgebra (carrier A) = A := rfl

section
variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
variable [HasCoequalizers (Center C)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : Center C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

attribute [local instance] Center.TensorColimits.createsShape

/-- The comparison to local modules over the given algebra with the given
multiplication. This version only needs coequalizers in both categories. -/
def centralEquivalence :
    BraidedEquivalence (Center (RightModules (carrier A))) (LocalModules A) :=
  moduleEquivalence (carrier A)

end

variable [HasColimitsOfSize.{0,0} C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

attribute [local instance] Center.TensorColimits.hasSize Center.TensorColimits.leftSize
  Center.TensorColimits.rightSize

/-- Schauenburg’s braided equivalence `Z(C_A) ≃ Z(C)⁰_A` for a commutative
algebra `A` in the center of a cocomplete monoidal category. In particular
neither separability nor connectedness of `A` is required. -/
def equivalence :
    BraidedEquivalence (Center (RightModules (carrier A))) (LocalModules A) :=
  centralEquivalence A

end CatLib.Schauenburg
