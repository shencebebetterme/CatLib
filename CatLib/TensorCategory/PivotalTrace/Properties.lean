/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.TensorCat.PivotalTrace.
-/
module
public import CatLib.TensorCategory.Pivotal.Linearity
public import CatLib.TensorCategory.Pivotal.IteratedTrace.Properties
public import CatLib.TensorCategory.PivotalTrace

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Trace calculus in a pivotal category -/

open CategoryTheory MonoidalCategory

universe v u

namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalStructure C]

theorem pivotalIso_inv_comp_comp {X Y : C} (f : X ⟶ Y) :
    (pivotalIso X).inv ≫ f ≫ (pivotalIso Y).hom = rightAdjointMate (rightAdjointMate f) := by
  rw [pivotalIso_naturality, Iso.inv_hom_id_assoc]

/-- In a pivotal category the two mates of every morphism agree. -/
theorem matesAgree {X Y : C} (f : X ⟶ Y) :
    @Pivotal.MatesAgree C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (leftDualPairing X) _ (leftDualPairing Y)
      f := by
  dsimp only [Pivotal.MatesAgree]
  symm
  dsimp only [Pivotal.leftMate]
  rw [leftDualPairing_coevaluation, leftDualPairing_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          ((Xᘁ : C) ◁ ((pivotalIso X).inv ≫ f ≫ (pivotalIso Y).hom)) ▷ (Yᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫
          (Xᘁ : C) ◁ rightAdjointMate (rightAdjointMate f)) ▷ (Yᘁ : C) ⊗≫
          (Xᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ⊗≫ 𝟙 _ := by
      rw [pivotalIso_inv_comp_comp]; monoidal
    _ = 𝟙 _ ⊗≫ η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          (rightAdjointMate f ▷ (((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ≫
            (Xᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [coevaluation_comp_rightAdjointMate]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Yᘁ : C) ⊗≫
          (Yᘁ : C) ◁ ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C)) ⊗≫ rightAdjointMate f ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = rightAdjointMate f := by
      rw [ExactPairing.evaluation_coevaluation'']; monoidal

end CatLib.ChosenPivotal
