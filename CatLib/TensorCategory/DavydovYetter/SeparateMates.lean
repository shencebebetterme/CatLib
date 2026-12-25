/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:48:04 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Dinatural
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Separating the dual factors of an input word

The mate for a product is the successive mate for its two factors,
after the canonical reversal of right duals.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
namespace Inputs

variable {C : Type u} {D : Type*} [Category.{v} C] [Category.{w} D] [MonoidalCategory D]
  {F : C ⥤ D} {n : ℕ} {P P' R R' Q : D}

variable [RightRigidCategory D] {W : D}

/-- Detach the last dual factor. -/
def separate (W R P : D) : (W ⊗ R)ᘁ ⊗ P ⟶ Rᘁ ⊗ (Wᘁ ⊗ P) :=
  (rightDualTensorIso W R).hom ▷ P ≫ (α_ _ _ _).hom

theorem reverse_eval (W R : D) :
    (rightDualTensorIso W R).hom ▷ (W ⊗ R) ≫ ε_ (W ⊗ R) (Rᘁ ⊗ Wᘁ) =
      ε_ (W ⊗ R) ((W ⊗ R)ᘁ) :=
  rightDualIso_evaluation (RightRigidCategory.rightDual _).exact ExactPairing.tensor

theorem reverse_mate (g : P ⟶ (W ⊗ R) ⊗ Q) :
    (tensorLeftHomEquiv P (W ⊗ R) ((W ⊗ R)ᘁ) Q).symm g =
      (rightDualTensorIso W R).hom ▷ P ≫
        (tensorLeftHomEquiv P (W ⊗ R) (Rᘁ ⊗ Wᘁ) Q).symm g := by
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, reverse_eval]

theorem separate_mate (f : P ⟶ W ⊗ (R ⊗ Q)) :
    (tensorLeftHomEquiv _ (W ⊗ R) ((W ⊗ R)ᘁ) Q).symm (f ≫ (α_ W R Q).inv) =
      separate W R P ≫ (tensorLeftHomEquiv _ R (Rᘁ) Q).symm
        ((tensorLeftHomEquiv P W (Wᘁ) _).symm f) := by
  rw [reverse_mate, separate, assoc]
  apply congrArg (_ ≫ ·)
  dsimp only [tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  rw [ExactPairing.tensor_evaluation]
  monoidal

theorem mate_post (a : P ⟶ W ⊗ R) (b : R ⟶ Q) :
    (tensorLeftHomEquiv P W (Wᘁ) Q).symm (a ≫ W ◁ b) =
      (tensorLeftHomEquiv P W (Wᘁ) R).symm a ≫ b := by
  apply (tensorLeftHomEquiv P W (Wᘁ) Q).injective
  rw [tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The new prefix is contracted against the dual on the other side. -/
def contract (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') : R'ᘁ ⊗ P' ⟶ Rᘁ ⊗ P :=
  bᘁ ▷ P' ≫ separate W R P' ≫ Rᘁ ◁ (tensorLeftHomEquiv P' W (Wᘁ) P).symm a

theorem contract_mate (a : P' ⟶ W ⊗ P) (b : W ⊗ R ⟶ R') (f : P ⟶ R ⊗ Q) :
    (tensorLeftHomEquiv _ R' (R'ᘁ) Q).symm
        (a ≫ W ◁ f ≫ (α_ _ _ _).inv ≫ b ▷ Q) =
      contract a b ≫ (tensorLeftHomEquiv _ R (Rᘁ) Q).symm f := by
  rw [contract, assoc, assoc, ← assoc a, ← assoc (a ≫ _),
    ← HopfDouble.slide, separate_mate, mate_post, tensorLeftHomEquiv_symm_naturality]

/-- After the cochain, evaluate the last letter against the crossing
of the target coefficient. -/
theorem last_mate (g : P ⟶ R ⊗ Q) (b : Q ⊗ W ⟶ W ⊗ Q) :
    (tensorLeftHomEquiv _ (R ⊗ W) ((R ⊗ W)ᘁ) Q).symm
        (g ▷ W ≫ (α_ R Q W).hom ≫ R ◁ b ≫ (α_ R W Q).inv) =
      separate R W (P ⊗ W) ≫
        Wᘁ ◁ ((α_ (Rᘁ) P W).inv ≫ (tensorLeftHomEquiv P R (Rᘁ) Q).symm g ▷ W) ≫
        (tensorLeftHomEquiv _ W (Wᘁ) Q).symm b := by
  have e := tensorLeftHomEquiv_tensor (Y' := Rᘁ) g (𝟙 W)
  rw [tensorHom_id, tensorHom_id] at e
  rw [← assoc, ← assoc, separate_mate, mate_post, e, tensorLeftHomEquiv_symm_naturality]

end Inputs
end CatLib.DavydovYetter.Bar
