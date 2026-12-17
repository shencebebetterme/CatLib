/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:06:10 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildPureProduct

/-! # Partial transposes of nested pairings -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Close the second input of a pairing using the specified right dual. -/
def transposeForm {U X : C} (Y : C) [ExactPairing X Y] (p : U ⊗ X ⟶ 𝟙_ C) : U ⟶ Y :=
  tensorRightHomEquiv U X Y (𝟙_ C) p ≫ (λ_ Y).hom

theorem transposeForm_contract {U X Y : C} [ExactPairing X Y] (f : U ⟶ Y) :
    transposeForm Y (f ▷ X ≫ ε_ X Y) = f := by
  let d : HasRightDual X := ⟨Y⟩
  have eq := @tensorRightHomEquiv_whiskerRight_comp_evaluation C _ _ X U d f
  change tensorRightHomEquiv U X Y (𝟙_ C) (f ▷ X ≫ ε_ X Y) = f ≫ (λ_ Y).inv at eq
  unfold transposeForm
  rw [eq,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem contract_transposeForm {U X Y : C} [ExactPairing X Y] (p : U ⊗ X ⟶ 𝟙_ C) :
    transposeForm Y p ▷ X ≫ ε_ X Y = p := by
  apply (tensorRightHomEquiv U X Y (𝟙_ C)).injective
  apply (cancel_mono (λ_ Y).hom).mp
  exact transposeForm_contract (transposeForm Y p)

/-- Nested contractions are the evaluation of the tensor product pairing. -/
theorem nestForm_contract {U V X Y X' Y' : C} [ExactPairing X X'] [ExactPairing Y Y']
    (f : U ⟶ X') (g : V ⟶ Y') :
    nestForm (P := (U,mop X)) (Q := (V,mop Y)) (f ▷ X ≫ ε_ X X') (g ▷ Y ≫ ε_ Y Y') =
      (f ⊗ₘ g) ▷ (Y ⊗ X) ≫ ε_ (Y ⊗ X) (X' ⊗ Y') := by
  rw [ExactPairing.tensor_evaluation]
  unfold nestForm
  dsimp only [Prod.fst, Prod.snd, unmop_mop]
  let b := g ▷ Y ≫ ε_ Y Y'
  calc
    _ = 𝟙 _ ⊗≫ ((U ◁ b ≫ f ▷ (𝟙_ C)) ▷ X) ⊗≫ ε_ X X' := by dsimp only [b]; monoidal
    _ = 𝟙 _ ⊗≫ ((f ▷ (V ⊗ Y) ≫ X' ◁ b) ▷ X) ⊗≫ ε_ X X' := by rw [whisker_exchange]
    _ = _ := by dsimp only [b]; rw [MonoidalCategory.tensorHom_def]; monoidal

/-- Taking a partial transpose converts nested contraction to tensor product of maps. -/
theorem transposeForm_nestForm {U V X Y X' Y' : C} [ExactPairing X X'] [ExactPairing Y Y']
    (f : U ⊗ X ⟶ 𝟙_ C) (g : V ⊗ Y ⟶ 𝟙_ C) :
    transposeForm (X' ⊗ Y') (nestForm (P := (U,mop X)) (Q := (V,mop Y)) f g) =
      transposeForm X' f ⊗ₘ transposeForm Y' g := by
  rw [← transposeForm_contract (X := Y ⊗ X) (transposeForm X' f ⊗ₘ transposeForm Y' g),
    ← nestForm_contract, contract_transposeForm, contract_transposeForm]

end CatLib.InternalHochschild
