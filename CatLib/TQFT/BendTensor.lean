module

public import CatLib.TQFT.Bends
public import CatLib.TensorCategory.Pivotal.PairingNorm

/-!
# Bending a concatenation of signed words

The pairing of `X ⊗ Y` with `Y⁺ ⊗ X⁺` is the tensor pairing. In particular
its cup and cap are nested, and the mate of `f ⊗ₘ g` is `g⁺ ⊗ₘ f⁺`.
The construction uses only uniqueness of the comparison between two
right duals and the tensor law for mates (EGNO, *Tensor Categories*, §2.10).
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
open FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Comparing successive pairings `P,Q,R` gives the direct comparison `P ≅ R`. -/
theorem rightDualIso_trans {X A B D : C}
    (P : ExactPairing X A) (Q : ExactPairing X B) (R : ExactPairing X D) :
    rightDualIso P Q ≪≫ rightDualIso Q R = rightDualIso P R := by
  apply rightDualIso_unique
  rw [Iso.trans_hom, whiskerLeft_comp, ← Category.assoc, rightDualIso_coevaluation,
    rightDualIso_coevaluation]

/-- Transporting a pairing by `e : B ≅ A` makes `e` its canonical comparison. -/
theorem rightDualIso_congrRight {X A B : C} (P : ExactPairing X A) (e : B ≅ A) :
    rightDualIso (@exactPairingCongrRight C _ _ _ _ _ P e) P = e := by
  have h := rightDualIso_unique P (@exactPairingCongrRight C _ _ _ _ _ P e) e.symm rfl
  exact congrArg Iso.symm h.symm

/-- The comparison of tensor pairings is the reversed tensor of comparisons,
`d_(X ⊗ Y) = d_Y ⊗ d_X`. No ambient choice of duals is needed. -/
theorem rightDualIso_tensor {X Y A B D E : C}
    (P : ExactPairing X A) (Q : ExactPairing Y B) (R : ExactPairing X D) (S : ExactPairing Y E) :
    rightDualIso (@ExactPairing.tensor C _ _ _ _ _ _ P Q)
      (@ExactPairing.tensor C _ _ _ _ _ _ R S) =
      rightDualIso Q S ⊗ᵢ rightDualIso P R := by
  have h := @tensorPairing_rightMate C _ _ X X Y Y
    (@HasRightDual.mk C _ _ _ D R) (@HasRightDual.mk C _ _ _ A P)
    (@HasRightDual.mk C _ _ _ E S) (@HasRightDual.mk C _ _ _ B Q) (𝟙 X) (𝟙 Y)
  rw [id_tensorHom_id] at h
  exact Iso.ext h

namespace TQFT.Word
variable {ι : Type*} [RightRigidCategory C] (F : ι → C) (p : PivotalStructure C)
local notation "E" => eval F

/-- The empty boundary uses the canonical pairing of `𝟙_ C` with itself. -/
theorem pairing_unit : pairing F p (𝟙_ (Word ι)) = exactPairingUnit (C := C) :=
  exactPairingCongrRight_rightDualIso exactPairingUnit
    (RightRigidCategory.rightDual (𝟙_ C)).exact

/-- Pairing `X ⊗ Y` with its reversal gives the nested tensor pairing. -/
theorem pairing_tensor (X Y : Word ι) :
    pairing F p (X ⊗ Y) =
      @ExactPairing.tensor C _ _ (E X) (E Y) (E (reverse X)) (E (reverse Y))
        (pairing F p X) (pairing F p Y) := by
  let A := (RightRigidCategory.rightDual (E X)).exact
  let B := (RightRigidCategory.rightDual (E Y)).exact
  let D := (RightRigidCategory.rightDual (E X ⊗ E Y)).exact
  let P := @ExactPairing.tensor C _ _ _ _ _ _ (pairing F p X) (pairing F p Y)
  let Q := @ExactPairing.tensor C _ _ _ _ _ _ A B
  have hX : rightDualIso (pairing F p X) A = reversal F p X :=
    rightDualIso_congrRight A _
  have hY : rightDualIso (pairing F p Y) B = reversal F p Y :=
    rightDualIso_congrRight B _
  have h : reversal F p (X ⊗ Y) = rightDualIso P D := by
    rw [← rightDualIso_trans P Q D]
    have t : rightDualIso P Q = reversal F p Y ⊗ᵢ reversal F p X := by
      unfold P Q
      rw [rightDualIso_tensor, hX, hY]
    rw [t]
    rfl
  change @exactPairingCongrRight C _ _ _ _ _ D (reversal F p (X ⊗ Y)) = P
  rw [h, exactPairingCongrRight_rightDualIso]

/-- The empty cup inserts a unit via `ρ⁻¹`. -/
@[simp] theorem cup_unit : cup F p (𝟙_ (Word ι)) = (ρ_ (𝟙_ C)).inv := by
  rw [cup, pairing_unit]
  rfl

/-- The empty cap removes a unit via `ρ`. -/
@[simp] theorem cap_unit : cap F p (𝟙_ (Word ι)) = (ρ_ (𝟙_ C)).hom := by
  rw [cap, pairing_unit]
  rfl

/-- Insert the `Y`-cup between the legs of the `X`-cup. -/
theorem cup_tensor (X Y : Word ι) :
    cup F p (X ⊗ Y) =
      cup F p X ⊗≫ (E X ◁ cup F p Y) ▷ E (reverse X) ⊗≫
        𝟙 ((E X ⊗ E Y) ⊗ (E (reverse Y) ⊗ E (reverse X))) := by
  rw [cup, pairing_tensor]
  rfl

/-- Remove the inner `X`-cap first, then the outer `Y`-cap. -/
theorem cap_tensor (X Y : Word ι) :
    cap F p (X ⊗ Y) =
      𝟙 ((E (reverse Y) ⊗ E (reverse X)) ⊗ (E X ⊗ E Y)) ⊗≫
        E (reverse Y) ◁ (cap F p X ▷ E Y) ⊗≫ cap F p Y := by
  rw [cap, pairing_tensor]
  rfl

-- Make the pairings explicit so that rewriting them leaves both Hom types fixed.
private abbrev mateOfPairings {A B D E' : C} (P : ExactPairing A D)
    (Q : ExactPairing B E') (f : A ⟶ B) : E' ⟶ D :=
  @rightAdjointMate C _ _ _ _ (@HasRightDual.mk C _ _ _ D P) (@HasRightDual.mk C _ _ _ E' Q) f

/-- Bending two adjacent coupons reverses their order, `(f ⊗ g)⁺ = g⁺ ⊗ f⁺`. -/
theorem mate_tensor {X Y U V : Word ι} (f : E X ⟶ E Y) (g : E U ⟶ E V) :
    mate F p (X := X ⊗ U) (Y := Y ⊗ V) (f ⊗ₘ g) = mate F p g ⊗ₘ mate F p f := by
  change mateOfPairings (pairing F p (X ⊗ U)) (pairing F p (Y ⊗ V)) (f ⊗ₘ g) = _
  rw [pairing_tensor, pairing_tensor]
  exact @tensorPairing_rightMate C _ _ _ _ _ _
    (reversedDual F p X) (reversedDual F p Y) (reversedDual F p U) (reversedDual F p V) f g

/-- Turning a cup for `X` yields the cap for `reverse X`. -/
theorem mate_cup (X : Word ι) :
    mate F p (X := 𝟙_ (Word ι)) (Y := X ⊗ reverse X) (cup F p X) =
      cap F p (reverse X) := by
  change mateOfPairings (pairing F p (𝟙_ (Word ι))) (pairing F p (X ⊗ reverse X))
    (cup F p X) = _
  rw [pairing_unit, pairing_tensor]
  exact @tensorPairing_cupMate C _ _ _ _ _ (pairing F p X) (pairing F p (reverse X))

/-- Turning a cap for `X` yields the cup for `reverse X`. -/
theorem mate_cap (X : Word ι) :
    mate F p (X := reverse X ⊗ X) (Y := 𝟙_ (Word ι)) (cap F p X) =
      cup F p (reverse X) := by
  change mateOfPairings (pairing F p (reverse X ⊗ X)) (pairing F p (𝟙_ (Word ι)))
    (cap F p X) = _
  rw [pairing_unit, pairing_tensor]
  exact @tensorPairing_capMate C _ _ _ _ _ (pairing F p X) (pairing F p (reverse X))

end TQFT.Word
end CatLib
