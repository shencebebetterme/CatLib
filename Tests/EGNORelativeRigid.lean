/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:59:09 +08:00
-/
import CatLib.TensorCategory.Center.RelativeRigid

/-! General duality used by the relative-center proof of EGNO 7.17.6. -/

open CategoryTheory MonoidalCategory CatLib

#check RelativeHalfBraiding.unit
#check RelativeHalfBraiding.cross_evaluation
#check RelativeHalfBraiding.mate_isIso
#check RelativeCenter.rightPairing
#check RelativeCenter.leftPairing
#check RelativeCenter.rigidCategory

noncomputable section

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal]

example [LeftRigidCategory C] [RightRigidCategory D] : RightRigidCategory (RelativeCenter F) :=
  inferInstance

example [RightRigidCategory C] [LeftRigidCategory D] : LeftRigidCategory (RelativeCenter F) :=
  inferInstance

variable [RigidCategory C] [RigidCategory D]

example : RigidCategory (RelativeCenter F) := inferInstance

example (Z : RelativeCenter F) : (Zᘁ).1 = (Z.1ᘁ : D) := rfl
example (Z : RelativeCenter F) : (ᘁZ).1 = (ᘁZ.1 : D) := rfl
example (Z : RelativeCenter F) : (η_ Z (Zᘁ)).f = η_ Z.1 (Z.1ᘁ) := rfl
example (Z : RelativeCenter F) : (ε_ Z (Zᘁ)).f = ε_ Z.1 (Z.1ᘁ) := rfl
example (Z : RelativeCenter F) : (η_ (ᘁZ) Z).f = η_ (ᘁZ.1) Z.1 := rfl
example (Z : RelativeCenter F) : (ε_ (ᘁZ) Z).f = ε_ (ᘁZ.1) Z.1 := rfl

end

#print axioms RelativeHalfBraiding.unit
#print axioms RelativeHalfBraiding.cross_evaluation
#print axioms RelativeHalfBraiding.mate_isIso
#print axioms RelativeCenter.rightPairing
#print axioms RelativeCenter.leftPairing
#print axioms RelativeCenter.rigidCategory
