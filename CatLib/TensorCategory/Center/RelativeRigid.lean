/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:58:39 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeRigidRight
public import CatLib.TensorCategory.Center.RelativeRigidReverse

/-! # Rigidity of the relative Drinfeld center

For any strong monoidal functor between rigid monoidal categories, the
relative center is rigid. Both dualities lift the corresponding ambient
ones. In particular this applies to the relative center in EGNO 7.17.6.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal]

section Left
variable [RightRigidCategory C]

/-- Obtain the crossing on an ambient left dual by reversing tensor
order, forming the right dual crossing and reversing back. -/
def RelativeHalfBraiding.leftDual {X : D} (b : RelativeHalfBraiding F X)
    (Y : D) [ExactPairing Y X] : RelativeHalfBraiding F Y := by
  let := reverseExactPairing Y X
  exact (b.reverse.rightDual (mop Y)).unreverse

namespace RelativeCenter

/-- An ambient left-dual pairing lifts with its original evaluation
and coevaluation. -/
@[instance_reducible] def leftPairing (Z : RelativeCenter F) (Y : D) [ExactPairing Y Z.1] :
    ExactPairing (C := RelativeCenter F) ⟨Y, Z.2.leftDual Y⟩ Z := by
  let := reverseExactPairing Y Z.1
  let A : RelativeCenter (reversedFunctor F) := ⟨mop Z.1, Z.2.reverse⟩
  let B : RelativeCenter (reversedFunctor F) := ⟨mop Y, A.2.rightDual (mop Y)⟩
  let : ExactPairing A B := rightPairing A (mop Y)
  exact unreversePairing A B

instance leftRigidCategory [LeftRigidCategory D] : LeftRigidCategory (RelativeCenter F) where
  leftDual Z := {
    leftDual := ⟨(ᘁZ.1 : D), Z.2.leftDual (ᘁZ.1)⟩
    exact := leftPairing Z (ᘁZ.1) }

end RelativeCenter
end Left

namespace RelativeCenter
variable [RigidCategory C] [RigidCategory D]

/-- Relative centers of strong monoidal functors between rigid categories
are rigid, independently of any linear or abelian structure. -/
instance rigidCategory : RigidCategory (RelativeCenter F) where

@[simp] theorem rightDual_fst (Z : RelativeCenter F) : (Zᘁ).1 = (Z.1ᘁ : D) := rfl

@[simp] theorem leftDual_fst (Z : RelativeCenter F) : (ᘁZ).1 = (ᘁZ.1 : D) := rfl

@[simp] theorem right_coevaluation_f (Z : RelativeCenter F) :
    (η_ Z (Zᘁ)).f = η_ Z.1 (Z.1ᘁ) := rfl

@[simp] theorem right_evaluation_f (Z : RelativeCenter F) :
    (ε_ Z (Zᘁ)).f = ε_ Z.1 (Z.1ᘁ) := rfl

@[simp] theorem left_coevaluation_f (Z : RelativeCenter F) :
    (η_ (ᘁZ) Z).f = η_ (ᘁZ.1) Z.1 := rfl

@[simp] theorem left_evaluation_f (Z : RelativeCenter F) :
    (ε_ (ᘁZ) Z).f = ε_ (ᘁZ.1) Z.1 := rfl

end RelativeCenter
end CatLib
