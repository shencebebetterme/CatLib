import CatLib.TQFT.TensorChannels

/-! # Binary fusion trees for a triple tensor product -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.ModularFunctor
open scoped Classical TensorProduct DirectSum

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (X Y Z T : C)

example :
    (⨁ i : SimpleClass C, (i.rep ⟶ X ⊗ Y) ⊗[k] (T ⟶ i.rep ⊗ Z)) ≃ₗ[k]
      (⨁ i : SimpleClass C, (i.rep ⟶ Y ⊗ Z) ⊗[k] (T ⟶ X ⊗ i.rep)) :=
  leftChannels k (X ⊗ Y) Z T ≪≫ₗ Linear.homCongr k (Iso.refl T) (α_ X Y Z) ≪≫ₗ
    (rightChannels k X (Y ⊗ Z) T).symm

example (i : SimpleClass C) (f : i.rep ⟶ X ⊗ Y) (g : T ⟶ i.rep ⊗ Z) :
    leftChannels k (X ⊗ Y) Z T (leftChannel k (X ⊗ Y) Z T i f g) = g ≫ f ▷ Z := by simp

example (i : SimpleClass C) (f : i.rep ⟶ Y ⊗ Z) (g : T ⟶ X ⊗ i.rep) :
    rightChannels k X (Y ⊗ Z) T (rightChannel k X (Y ⊗ Z) T i f g) = g ≫ X ◁ f := by simp

#print axioms representableChannels
#print axioms representableChannels_lof
#print axioms leftChannel
#print axioms rightChannel
#print axioms leftChannels
#print axioms rightChannels
#print axioms leftChannels_leftChannel
#print axioms rightChannels_rightChannel
