/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:13:36 +08:00
-/
module

public import CatLib.FusionCategory.CondensableAction
public import CatLib.FusionCategory.Pointed.PointedCore
public import CatLib.TensorCategory.Extension.InvertibleCoefficients

/-! # Equivariance of the pointed part of a condensable algebra

The action on the pointed subalgebra is determined by the action on
invertible classes. Its stabilizer contains the stabilizer of the
original algebra, which may have noninvertible summands.
-/

@[expose] public section
namespace CatLib
open CategoryTheory CondensableAlgebraClass
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type*} [Field k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D] [BraidedCategory C] [BraidedCategory D]

namespace LinearBraidedEquivalence
variable (E : LinearBraidedEquivalence k C D) (x : CondensableAlgebraClass k C)

theorem support_condensableClasses :
    (support (E.condensableClasses x)).val =
      (support x).val.map (Units.map (Skeleton.monoidHom E.equiv.functor)) :=
  support_mapEmbedding E.equiv.functor E.equiv.fullyFaithfulFunctor x

variable [IsAlgClosed k]

theorem pointedPart_condensableClasses :
    pointedPart (E.condensableClasses x) = E.condensableClasses (pointedPart x) :=
  pointedPart_mapEmbedding E.equiv.functor E.equiv.fullyFaithfulFunctor x

/-- Transporting the pointed parts is equivalent to transporting the
corresponding subgroups of invertibles. -/
theorem map_pointedPart_iff (y : CondensableAlgebraClass k D) :
    E.condensableClasses (pointedPart x) = pointedPart y ↔
      (support (pointedPart x)).val.map (Units.map (Skeleton.monoidHom E.equiv.functor)) =
        (support (pointedPart y)).val := by
  have h : pointedPart (E.condensableClasses (pointedPart x)) =
      E.condensableClasses (pointedPart x) := by
    rw [pointedPart_condensableClasses, pointedPart_idem]
  rw [eq_iff_support_eq_of_pointed h (pointedPart_idem y), support_condensableClasses]

end LinearBraidedEquivalence

namespace BraidedAutEquivClass
variable (g : BraidedAutEquivClass k C) (x : CondensableAlgebraClass k C)

theorem support_smul :
    (support (g • x)).val =
      (support x).val.map (invertibleAction k C g).toMonoidHom := by
  refine Quotient.inductionOn g ?_
  exact fun E => E.support_condensableClasses x

variable [IsAlgClosed k]

theorem pointedPart_smul : pointedPart (g • x) = g • pointedPart x := by
  refine Quotient.inductionOn g ?_
  exact fun E => E.pointedPart_condensableClasses x

theorem smul_pointedPart_iff (y : CondensableAlgebraClass k C) :
    g • pointedPart x = pointedPart y ↔
      (support (pointedPart x)).val.map (invertibleAction k C g).toMonoidHom =
        (support (pointedPart y)).val := by
  refine Quotient.inductionOn g ?_
  exact fun E => E.map_pointedPart_iff x y

/-- The exact stabilizer of the pointed subalgebra. -/
theorem mem_stabilizer_pointedPart_iff :
    g ∈ MulAction.stabilizer (BraidedAutEquivClass k C) (pointedPart x) ↔
      (support (pointedPart x)).val.map (invertibleAction k C g).toMonoidHom =
        (support (pointedPart x)).val :=
  smul_pointedPart_iff g x x

theorem stabilizer_le_pointedPart :
    MulAction.stabilizer (BraidedAutEquivClass k C) x ≤
      MulAction.stabilizer (BraidedAutEquivClass k C) (pointedPart x) := by
  intro g hg
  rw [MulAction.mem_stabilizer_iff, ← pointedPart_smul, MulAction.mem_stabilizer_iff.mp hg]

end BraidedAutEquivClass
end CatLib
