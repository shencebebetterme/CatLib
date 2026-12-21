/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:34:45 +08:00
-/
module

public import CatLib.TensorCategory.Distinguished.RadfordNaturality
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Tensor products of the two projective pairings

Each of the two outer identities expands evaluation and coevaluation
for a tensor product. The middle identity moves a left and a right
adjunction past one another. Together they give the hexagon of (7.64).
-/

@[expose] public section
noncomputable section
namespace CatLib.Radford
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
  {D : C}

namespace Pairing
variable (t : Pairing k D)
attribute [local instance 2000] LeftRigidCategory.leftDual RightRigidCategory.rightDual

variable (X Y L M R S U W V Z : C)
    [ExactPairing L X] [ExactPairing M Y] [ExactPairing X R] [ExactPairing Y S]
    [ExactPairing U L] [ExactPairing W M] [ExactPairing R V] [ExactPairing S Z]
    (P : C) [Projective P]

set_option maxHeartbeats 1000000

/-- Expanding the two left duals of a tensor product. -/
theorem leftForm_tensor (g : P ⟶ (U ⊗ W) ⊗ D) (a : X ⊗ Y ⟶ P) :
    letI := projective_tensor_left L P
    t.leftForm (X ⊗ Y) (M ⊗ L) (U ⊗ W) P g a =
      t.leftForm Y M W (L ⊗ P)
        ((tensorLeftHomEquiv P U L (W ⊗ D)).symm (g ≫ (α_ _ _ _).hom))
        (tensorLeftHomEquiv Y L X P a) := by
  have := projective_tensor_left L P
  have := projective_tensor_left (M ⊗ L) P
  have := projective_tensor_left M (L ⊗ P)
  rw [leftForm_apply, leftForm_apply]
  let b := (tensorLeftHomEquiv P U L (W ⊗ D)).symm (g ≫ (α_ U W D).hom)
  have cap : (tensorLeftHomEquiv P (U ⊗ W) (M ⊗ L) D).symm g =
      (α_ M L P).hom ≫ (tensorLeftHomEquiv (L ⊗ P) W M D).symm b := by
    dsimp [b, tensorLeftHomEquiv]
    rw [ExactPairing.tensor_evaluation]
    monoidal
  rw [cap, t.natural]
  congr 1
  dsimp [tensorLeftHomEquiv]
  rw [ExactPairing.tensor_coevaluation]
  monoidal

/-- Expanding the two right duals of a tensor product. -/
theorem rightForm_tensor (g : P ⟶ D ⊗ (V ⊗ Z)) (a : X ⊗ Y ⟶ P) :
    letI := projective_tensor_right P S
    t.rightForm (X ⊗ Y) (S ⊗ R) (V ⊗ Z) P g a =
      t.rightForm X R V (P ⊗ S)
        ((tensorRightHomEquiv P S Z (D ⊗ V)).symm (g ≫ (α_ _ _ _).inv))
        (tensorRightHomEquiv X Y S P a) := by
  have := projective_tensor_right P S
  have := projective_tensor_right P (S ⊗ R)
  have := projective_tensor_right (P ⊗ S) R
  rw [rightForm_apply, rightForm_apply]
  let b := (tensorRightHomEquiv P S Z (D ⊗ V)).symm (g ≫ (α_ D V Z).inv)
  have cap : (tensorRightHomEquiv P (S ⊗ R) (V ⊗ Z) D).symm g =
      (α_ P S R).inv ≫ (tensorRightHomEquiv (P ⊗ S) R V D).symm b := by
    dsimp [b, tensorRightHomEquiv]
    rw [ExactPairing.tensor_evaluation]
    monoidal
  rw [cap, t.natural]
  congr 1
  dsimp [tensorRightHomEquiv]
  rw [ExactPairing.tensor_coevaluation]
  monoidal

/-- Moving the two outside tensor factors in either order gives the same value. -/
theorem forms_exchange (g : P ⟶ U ⊗ (D ⊗ Z)) (a : X ⊗ Y ⟶ P) :
    letI := projective_tensor_left L P
    letI := projective_tensor_right P S
    t.rightForm Y S Z (L ⊗ P)
        ((tensorLeftHomEquiv P U L (D ⊗ Z)).symm g)
        (tensorLeftHomEquiv Y L X P a) =
      t.leftForm X L U (P ⊗ S)
        ((tensorRightHomEquiv P S Z (U ⊗ D)).symm (g ≫ (α_ _ _ _).inv))
        (tensorRightHomEquiv X Y S P a) := by
  have := projective_tensor_left L P
  have := projective_tensor_right P S
  have := projective_tensor_right (L ⊗ P) S
  have := projective_tensor_left L (P ⊗ S)
  rw [rightForm_apply, leftForm_apply]
  let b := (tensorRightHomEquiv P S Z (U ⊗ D)).symm (g ≫ (α_ U D Z).inv)
  have cap : (tensorRightHomEquiv (L ⊗ P) S Z D).symm
      ((tensorLeftHomEquiv P U L (D ⊗ Z)).symm g) =
      (α_ L P S).hom ≫ (tensorLeftHomEquiv (P ⊗ S) U L D).symm b := by
    dsimp [b, tensorLeftHomEquiv, tensorRightHomEquiv]
    calc
      _ = (L ◁ g) ▷ S ⊗≫ (ε_ U L ▷ (D ⊗ Z ⊗ S) ≫ (𝟙_ C) ◁ D ◁ ε_ S Z) ⊗≫ 𝟙 D := by
        monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal
  rw [cap, t.natural]
  congr 1
  dsimp [tensorLeftHomEquiv, tensorRightHomEquiv]
  calc
    _ = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ η_ Y S ≫ η_ L X ▷ (Y ⊗ S)) ⊗≫ (L ◁ a) ▷ S ⊗≫ 𝟙 _ := by
      monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

end Pairing
end CatLib.Radford
