/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from Canon.Lemmas.TensorCat.PivotalTrace.
-/
module
public import Canon.Lemmas.Pivotal.Trace.Additional
public import Canon.Lemmas.TensorCat.PivotalCyclic.Additional
public import Canon.Lemmas.TensorCat.PivotalTrace

@[expose] public section
/-! # Trace calculus in a pivotal category -/

open CategoryTheory MonoidalCategory

universe v u

namespace CategoryTheory

namespace PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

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

/-- Cyclicity of the right trace. -/
theorem rightTrace_comp_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    rightTrace (f ≫ g) = rightTrace (g ≫ f) := by
  rw [rightTrace_eq, rightTrace_eq]
  exact @Pivotal.rightTrace_cyclic C _ _ X (Xᘁ : C) Y (Yᘁ : C) _ (leftDualPairing X) _
    (leftDualPairing Y) f (matesAgree f) g

/-- The right trace of an endomorphism of `X ⊗ Y` is the right trace of its partial trace over
the right factor `Y`. -/
theorem rightTrace_tensor {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    rightTrace h =
      rightTrace (@Pivotal.rightPartialTrace C _ _ Y (Yᘁ : C) _ (leftDualPairing Y) X X h) := by
  rw [rightTrace_eq, rightTrace_eq,
    ← @Pivotal.rightTrace_tensor C _ _ Y (Yᘁ : C) _ (leftDualPairing Y) X (Xᘁ : C) _
      (leftDualPairing X) h]
  dsimp only [Pivotal.rightTrace]
  rw [← leftDualPairing_tensor_evaluation,
    ← coevaluation_comp_whiskerLeft_rightDualIso_inv (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))]
  simp only [Category.assoc]
  rw [← whisker_exchange_assoc]
  rfl

/-- The right trace of `α ▷ Z ≫ h` is the right trace of `α` composed with the partial trace of
`h` over `Z`. -/
theorem rightTrace_whiskerRight_comp {X Y Z : C} (α : X ⟶ Y) (h : Y ⊗ Z ⟶ X ⊗ Z) :
    rightTrace (α ▷ Z ≫ h) =
      rightTrace (α ≫ @Pivotal.rightPartialTrace C _ _ Z (Zᘁ : C) _ (leftDualPairing Z) Y X h) := by
  rw [rightTrace_tensor, @Pivotal.rightPartialTrace_comp_left C _ _ Z (Zᘁ : C) _
    (leftDualPairing Z)]

/-- The left trace of `Z ◁ α ≫ h` is the left trace of `α` composed with the partial trace of
`h` over `Z`. -/
theorem leftTrace_whiskerLeft_comp {X Y Z : C} (α : X ⟶ Y) (h : Z ⊗ Y ⟶ Z ⊗ X) :
    leftTrace (Z ◁ α ≫ h) =
      leftTrace (α ≫ @Pivotal.leftPartialTrace C _ _ Z (Zᘁ : C) _ (leftDualPairing Z) Y X h) := by
  rw [leftTrace_tensor, @Pivotal.leftPartialTrace_comp_left C _ _ Z (Zᘁ : C) _
    (leftDualPairing Z)]

end PivotalCategoryB

end CategoryTheory
