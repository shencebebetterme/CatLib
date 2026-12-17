/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:20:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildCoefficientProduct

/-! # Change of the two factors in a transposed pairing -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]
  {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

/-- Any change of the two entries acts on a transposed pairing by its maps on
the first variable and the mate of its map on the second variable. -/
theorem transposeForm_transport (u : X' ⟶ Y') (v : X ⟶ Y) (p : Y' ⊗ Y ⟶ 𝟙_ C) :
    transposeForm X' ((u ⊗ₘ v) ≫ p) =
      (u ≫ transposeForm Y' p) ≫ transposeForm X' (Y' ◁ v ≫ ε_ Y Y') := by
  let d := transposeForm Y' p
  let t := transposeForm X' (Y' ◁ v ≫ ε_ Y Y')
  have e : (u ⊗ₘ v) ≫ p = ((u ≫ d) ≫ t) ▷ X ≫ ε_ X X' := by
    rw [comp_whiskerRight,Category.assoc]
    have tr : t ▷ X ≫ ε_ X X' = Y' ◁ v ≫ ε_ Y Y' := contract_transposeForm _
    rw [tr,comp_whiskerRight,Category.assoc,← whisker_exchange_assoc d v,← Category.assoc,
      ← MonoidalCategory.tensorHom_def]
    exact (congrArg ((u ⊗ₘ v) ≫ ·) (contract_transposeForm (Y := Y') p)).symm
  rw [e,transposeForm_contract]

/-- A change of labels that preserves the identity endomorphism acts by conjugation. -/
theorem transposeForm_transport_of_identity (u : X' ≅ Y') (v : X ⟶ Y)
    (unit : transposeForm X' ((u.hom ⊗ₘ v) ≫ ε_ Y Y') = 𝟙 X') (p : Y' ⊗ Y ⟶ 𝟙_ C) :
    transposeForm X' ((u.hom ⊗ₘ v) ≫ p) = u.hom ≫ transposeForm Y' p ≫ u.inv := by
  have idY : transposeForm Y' (ε_ Y Y') = 𝟙 Y' := by
    simpa only [id_whiskerRight,Category.id_comp] using transposeForm_contract (X := Y) (𝟙 Y')
  rw [transposeForm_transport,idY,Category.comp_id] at unit
  have iv : transposeForm X' (Y' ◁ v ≫ ε_ Y Y') = u.inv := by
    rw [← Iso.eq_inv_comp,Category.comp_id] at unit
    exact unit
  rw [transposeForm_transport,iv,Category.assoc]

section
open CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped MonoidalLeftAction
variable {E : Type*} [Category* E] [MonoidalCategory E] {J : C × Cᴹᵒᵖ ⥤ E} [J.Monoidal]
  [MonoidalLeftAction E C] (r : RegularEnvelopingAction J) {A : E}
  (h : ModuleInternalHom E (𝟙_ C) (𝟙_ C) A) {P Q : C × Cᴹᵒᵖ}
  [ExactPairing P.2.unmop P.1] [ExactPairing Q.2.unmop Q.1]

/-- Coordinates of a generalized element, relative to the supplied dual pairing. -/
def coordinate (p : J.obj P ⟶ A) : P.1 ⟶ P.1 := transposeForm _ (pureForm r h P p)

/-- A rebracketing of the two tensor words acts by conjugation. It suffices to
check that the reference element has identity coordinates before and after the
rebracketing. -/
theorem coordinate_relabel (e : P ≅ Q) (b : J.obj Q ⟶ A)
    (hQ : coordinate r h b = 𝟙 Q.1) (hP : coordinate r h (J.map e.hom ≫ b) = 𝟙 P.1)
    (p : J.obj Q ⟶ A) :
    coordinate r h (J.map e.hom ≫ p) = e.hom.1 ≫ coordinate r h p ≫ e.inv.1 := by
  have cap : pureForm r h Q b = ε_ Q.2.unmop Q.1 := by
    have e' := contract_transposeForm (Y := Q.1) (pureForm r h Q b)
    change coordinate r h b ▷ Q.2.unmop ≫ _ = _ at e'
    rw [hQ,id_whiskerRight,Category.id_comp] at e'
    exact e'.symm
  unfold coordinate at hP ⊢
  rw [pureForm_natural,cap] at hP
  rw [pureForm_natural]
  exact transposeForm_transport_of_identity (X := P.2.unmop) (Y := Q.2.unmop) (X' := P.1) (Y' := Q.1) ((CategoryTheory.Prod.fst _ _).mapIso e) e.hom.2.unmop hP _

end
end CatLib.InternalHochschild
