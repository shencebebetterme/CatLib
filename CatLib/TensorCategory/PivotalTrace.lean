/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.Linearity
public import CatLib.TensorCategory.Pivotal.IteratedTrace
public import CatLib.TensorCategory.ExactPairing.Laws
public import CatLib.TensorCategory.PivotalOfDuals

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Trace calculus in a pivotal category -/

open CategoryTheory MonoidalCategory

universe v u

namespace CatLib.ChosenPivotal
open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalStructure C]

/-- The pivotal isomorphism makes the right dual `Xᘁ` a left dual of `X` as well. -/
@[instance_reducible]
def leftDualPairing (X : C) : ExactPairing (Xᘁ : C) X :=
  exactPairingCongrRight (pivotalIso X)

theorem leftDualPairing_coevaluation (X : C) :
    @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (leftDualPairing X) =
      η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ (pivotalIso X).inv :=
  rfl

theorem leftDualPairing_evaluation (X : C) :
    @ExactPairing.evaluation _ _ _ (Xᘁ : C) X (leftDualPairing X) =
      (pivotalIso X).hom ▷ (Xᘁ : C) ≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) :=
  rfl

theorem rightTrace_eq {X : C} (f : X ⟶ X) :
    rightTrace f = @Pivotal.leftTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) f := by
  dsimp only [rightTrace, PivotalStructure.rightTrace, rotationCup, Pivotal.leftTrace]
  rw [leftDualPairing_coevaluation]
  simp

theorem leftTrace_eq {X : C} (f : X ⟶ X) :
    leftTrace f = @Pivotal.rightTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) f := by
  simp only [leftTrace_formula, quantumTraceToDoubleDual, leftQuantumTrace, leftQuantumTrace, Pivotal.rightTrace]
  rw [leftDualPairing_evaluation]
  simp

/-- The evaluation of the tensor product of the left-duality pairings of `Y` and `X`, in terms
of the pivotal isomorphisms and the tensor product of the chosen pairings of `Yᘁ` and `Xᘁ`. -/
theorem tensor_leftDualPairing_evaluation (X Y : C) :
    @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (leftDualPairing Y)
          (leftDualPairing X)) =
      ((pivotalIso X).hom ⊗ₘ (pivotalIso Y).hom) ▷ ((Yᘁ : C) ⊗ (Xᘁ : C)) ≫
        ε_ ((Yᘁ : C) ⊗ (Xᘁ : C)) (((Xᘁ : C)ᘁ : C) ⊗ ((Yᘁ : C)ᘁ : C)) := by
  let _ := leftDualPairing X
  let _ := leftDualPairing Y
  rw [ExactPairing.tensor_evaluation, ExactPairing.tensor_evaluation, tensorHom_def']
  rw [leftDualPairing_evaluation, leftDualPairing_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (((pivotalIso Y).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          (X ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C)) ≫
            (pivotalIso X).hom ▷ (𝟙_ C ⊗ (Xᘁ : C))) ⊗≫ ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (((pivotalIso Y).hom ▷ (Yᘁ : C)) ▷ (Xᘁ : C)) ⊗≫
          ((pivotalIso X).hom ▷ ((((Yᘁ : C)ᘁ : C) ⊗ (Yᘁ : C)) ⊗ (Xᘁ : C)) ≫
            ((Xᘁ : C)ᘁ : C) ◁ (ε_ (Yᘁ : C) ((Yᘁ : C)ᘁ : C) ▷ (Xᘁ : C))) ⊗≫
          ε_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) := by
      rw [whisker_exchange]
    _ = _ := by
      monoidal

/-- Under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the left-duality pairing of a tensor
product is the tensor product of the left-duality pairings: the evaluations agree. -/
theorem leftDualPairing_tensor_evaluation (X Y : C) :
    (X ⊗ Y) ◁ (rightDualTensorIso X Y).inv ≫
        @ExactPairing.evaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (leftDualPairing (X ⊗ Y)) =
      @ExactPairing.evaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (leftDualPairing Y)
          (leftDualPairing X)) := by
  rw [tensor_leftDualPairing_evaluation, ← pivotalIso_tensor, leftDualPairing_evaluation]
  dsimp only [doubleDual, doubleDualTensor, dualIso, Iso.trans_inv, Iso.symm_inv, rightDualTensorIso]
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightDualIso_hom_whiskerRight_evaluation, rightAdjointMate_comp_evaluation,
    ← Category.assoc, ← Category.assoc, whisker_exchange]

/-- Under the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, the left-duality pairing of a tensor
product is the tensor product of the left-duality pairings: the coevaluations agree. -/
theorem leftDualPairing_tensor_coevaluation (X Y : C) :
    @ExactPairing.coevaluation _ _ _ ((X ⊗ Y)ᘁ : C) (X ⊗ Y) (leftDualPairing (X ⊗ Y)) ≫
        (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) =
      @ExactPairing.coevaluation _ _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) (X ⊗ Y)
        (@ExactPairing.tensor _ _ _ (Yᘁ : C) (Xᘁ : C) Y X (leftDualPairing Y)
          (leftDualPairing X)) :=
  ExactPairing.coevaluation_eq_of_evaluation_eq
    (@exactPairingCongrLeft C _ _ ((Yᘁ : C) ⊗ (Xᘁ : C)) ((X ⊗ Y)ᘁ : C) (X ⊗ Y)
      (leftDualPairing (X ⊗ Y)) (rightDualTensorIso X Y).symm) _
    (leftDualPairing_tensor_evaluation X Y)

/-- The right trace of an endomorphism of `X ⊗ Y` is the left trace of its partial trace over
the left factor `X`. -/
theorem rightTrace_tensor {X Y : C} (h : X ⊗ Y ⟶ X ⊗ Y) :
    rightTrace h =
      rightTrace (@Pivotal.leftPartialTrace C _ _ X (Xᘁ : C) _ (leftDualPairing X) Y Y h) := by
  rw [rightTrace_eq, rightTrace_eq,
    ← @Pivotal.leftTrace_tensor C _ _ X (Xᘁ : C) _ (leftDualPairing X) Y (Yᘁ : C) _
      (leftDualPairing Y) h]
  dsimp only [Pivotal.leftTrace]
  rw [← leftDualPairing_tensor_coevaluation,
    ← rightDualIso_hom_whiskerRight_evaluation (HasRightDual.exact (X := X ⊗ Y))
      (ExactPairing.tensor (X₁ := X) (Y₁ := (Xᘁ : C)) (X₂ := Y) (Y₂ := (Yᘁ : C)))]
  simp only [Category.assoc]
  rw [whisker_exchange_assoc]
  rfl

/-- The dimension of an object is the coevaluation of its left-duality pairing followed by the
evaluation of its right dual. -/
theorem rightDim_eq (X : C) :
    rightDim X = @ExactPairing.coevaluation _ _ _ (Xᘁ : C) X (leftDualPairing X) ≫ ε_ X (Xᘁ : C) := by
  dsimp only [rightDim]
  rw [rightTrace_eq]
  simp [Pivotal.leftTrace]

/-- The dimension of the unit object is an isomorphism. -/
theorem isIso_rightDim_unit : IsIso (rightDim (𝟙_ C)) := by
  rw [rightDim_eq]
  have h₁ := @ExactPairing.isIso_coevaluation_unit_right C _ _ _ (leftDualPairing (𝟙_ C))
  have h₂ := @ExactPairing.isIso_evaluation_unit_left C _ _ _
    (@HasRightDual.exact C _ _ (𝟙_ C) (RightRigidCategory.rightDual (𝟙_ C)))
  exact IsIso.comp_isIso

end CatLib.ChosenPivotal
