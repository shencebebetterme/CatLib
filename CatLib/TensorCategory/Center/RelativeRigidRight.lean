/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:56:55 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeRigidMate
public import CatLib.TensorCategory.Center.RelativeRigidUnit

/-! # Right duals in a relative center

Mating a crossing against the image of a left dual gives an isomorphism.
The two triangle identities are inherited from the ambient category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {F : C ⥤ D} [F.Monoidal]

namespace RelativeHalfBraiding
variable {X : D} (b : RelativeHalfBraiding F X) (Y : D) [ExactPairing X Y]

/-- The cap used to test the mate is the image of the left-dual cap. -/
theorem isIso_mate [LeftRigidCategory C] (T : C) : IsIso (mate (Y := Y) (b.β T)) := by
  let := mapExactPairing F (ᘁT) T
  exact mate_isIso (b.β (ᘁT)) (b.β T) (b.cross_evaluation (ᘁT) T)

/-- The relative half-braiding on an arbitrary right dual of `X`. -/
def rightDualOfMate (iso : ∀ T, IsIso (mate (Y := Y) (b.β T))) : RelativeHalfBraiding F Y where
  β T := by
    let := iso T
    exact asIso (mate (Y := Y) (b.β T))
  naturality f := mate_natural _ (b.naturality f)
  monoidal U V := by
    let j := (Functor.Monoidal.μIso F U V).hom
    have h : X ◁ j ≫ (b.β (U ⊗ V)).hom = (crossTests (b.β U) (b.β V)).hom ≫ j ▷ X := by
      simpa only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom, Category.assoc] using b.monoidal U V
    have w := mate_natural (Y := Y) j h
    rw [mate_crossTests] at w
    simpa only [Category.assoc] using! w

def rightDual [LeftRigidCategory C] : RelativeHalfBraiding F Y :=
  b.rightDualOfMate Y (b.isIso_mate Y)

end RelativeHalfBraiding

namespace RelativeCenter

/-- The pairing with any right dual of the underlying object lifts through
the forgetful functor, with the original cup and cap. -/
@[instance_reducible] def rightPairingOfMate (Z : RelativeCenter F) (Y : D) [ExactPairing Z.1 Y]
    (h : ∀ T, IsIso (RelativeHalfBraiding.mate (Y := Y) (Z.2.β T))) :
    ExactPairing Z (⟨Y, Z.2.rightDualOfMate Y h⟩ : RelativeCenter F) where
  coevaluation' := ⟨η_ Z.1 Y, fun T => RelativeHalfBraiding.mate_cup_central (Z.2.β T)⟩
  evaluation' := ⟨ε_ Z.1 Y, fun T => RelativeHalfBraiding.mate_cap_central (Z.2.β T)⟩
  coevaluation_evaluation' := Hom.ext (ExactPairing.coevaluation_evaluation Z.1 Y)
  evaluation_coevaluation' := Hom.ext (ExactPairing.evaluation_coevaluation Z.1 Y)

variable [LeftRigidCategory C]

@[instance_reducible] def rightPairing (Z : RelativeCenter F) (Y : D) [ExactPairing Z.1 Y] :
    ExactPairing Z (⟨Y, Z.2.rightDual Y⟩ : RelativeCenter F) :=
  rightPairingOfMate Z Y (Z.2.isIso_mate Y)

/-- Only left rigidity of the test category and right rigidity of the
ambient category are needed for right duals. -/
instance rightRigidCategory [RightRigidCategory D] : RightRigidCategory (RelativeCenter F) where
  rightDual Z := {
    rightDual := ⟨(Z.1ᘁ : D), Z.2.rightDual (Z.1ᘁ)⟩
    exact := rightPairing Z (Z.1ᘁ) }

end RelativeCenter
end CatLib
