import CatLib.TQFT.BendTensor

/-! # Public tests for bending tensor words and ordered coupon blocks -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.TQFT
open scoped MonoidalCategory
variable {ι : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (F : ι → C) (p : PivotalStructure C) (X Y U V : Word ι)
local notation "E" => Word.eval F

example : Word.pairing F p (𝟙_ (Word ι)) = exactPairingUnit (C := C) :=
  Word.pairing_unit F p

example : Word.pairing F p (X ⊗ Y) =
    @ExactPairing.tensor C _ _ (E X) (E Y) (E (Word.reverse X)) (E (Word.reverse Y))
      (Word.pairing F p X) (Word.pairing F p Y) :=
  Word.pairing_tensor F p X Y

example : Word.cup F p (X ⊗ Y) =
    Word.cup F p X ⊗≫ (E X ◁ Word.cup F p Y) ▷ E (Word.reverse X) ⊗≫
      𝟙 ((E X ⊗ E Y) ⊗ (E (Word.reverse Y) ⊗ E (Word.reverse X))) :=
  Word.cup_tensor F p X Y

example : Word.cap F p (X ⊗ Y) =
    𝟙 ((E (Word.reverse Y) ⊗ E (Word.reverse X)) ⊗ (E X ⊗ E Y)) ⊗≫
      E (Word.reverse Y) ◁ (Word.cap F p X ▷ E Y) ⊗≫ Word.cap F p Y :=
  Word.cap_tensor F p X Y

example (f : E X ⟶ E Y) (g : E U ⟶ E V) :
    Word.mate F p (X := X ⊗ U) (Y := Y ⊗ V) (f ⊗ₘ g) =
      Word.mate F p g ⊗ₘ Word.mate F p f :=
  Word.mate_tensor F p f g

example : Word.mate F p (X := 𝟙_ (Word ι)) (Y := X ⊗ Word.reverse X) (Word.cup F p X) =
    Word.cap F p (Word.reverse X) :=
  Word.mate_cup F p X

example : Word.mate F p (X := Word.reverse X ⊗ X) (Y := 𝟙_ (Word ι)) (Word.cap F p X) =
    Word.cup F p (Word.reverse X) :=
  Word.mate_cap F p X

#print axioms CatLib.rightDualIso_trans
#print axioms CatLib.rightDualIso_congrRight
#print axioms CatLib.rightDualIso_tensor
#print axioms Word.pairing_unit
#print axioms Word.pairing_tensor
#print axioms Word.cup_unit
#print axioms Word.cap_unit
#print axioms Word.cup_tensor
#print axioms Word.cap_tensor
#print axioms Word.mate_tensor
#print axioms Word.mate_cup
#print axioms Word.mate_cap
