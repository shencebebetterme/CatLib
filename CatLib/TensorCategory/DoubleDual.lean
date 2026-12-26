/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Semisimple.SimpleEmbedding
public import CatLib.CategoryTheory.Semisimple.Families
public import CatLib.CategoryTheory.Semisimple.CompositionMultiplicity
public import CatLib.TensorCategory.Semisimple.Criteria
public import CatLib.TensorCategory.Semisimple.SimpleTensorUnit
public import CatLib.TensorCategory.Laws
public import CatLib.TensorCategory.Rigidity.DualPairing

@[expose] public section
open CatLib
/-!
# Mates and idempotents of dual objects

Under a right duality the mate correspondence preserves zero morphisms
and idempotents. The isomorphism between a simple object and its double
dual in a multifusion category is proved in `LeftRightDual`.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace CatLib.FusionCategory

universe w v u

section Mate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X Y : C} [HasRightDual X]
  [HasRightDual Y]

/-- The endomorphism whose transpose is a given one. -/
def untranspose (h : Yᘁ ⟶ Xᘁ) : X ⟶ Y :=
  (λ_ X).inv ≫ η_ Y Yᘁ ▷ X ≫ (α_ _ _ _).hom ≫ Y ◁ (h ▷ X ≫ ε_ X Xᘁ) ≫ (ρ_ Y).hom

theorem untranspose_rightAdjointMate (f : X ⟶ Y) : untranspose (fᘁ) = f := by
  rw [untranspose, rightAdjointMate_comp_evaluation]
  calc
    _ = 𝟙 _ ⊗≫ (η_ Y Yᘁ ▷ X ≫ (Y ⊗ (Yᘁ : C)) ◁ f) ⊗≫ Y ◁ ε_ Y Yᘁ ⊗≫ 𝟙 _ := by monoidal
    _ = f ⊗≫ (η_ Y Yᘁ ▷ Y ⊗≫ Y ◁ ε_ Y Yᘁ) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]; monoidal
    _ = f := by rw [evaluation_coevaluation'']; monoidal

theorem rightAdjointMate_untranspose (h : Yᘁ ⟶ Xᘁ) : (untranspose h)ᘁ = h := by
  refine hom_rightDual_ext (X := X) ?_
  rw [rightAdjointMate_comp_evaluation, untranspose]
  generalize h ▷ X ≫ ε_ X Xᘁ = m
  calc
    _ = 𝟙 _ ⊗≫ (Yᘁ : C) ◁ (η_ Y Yᘁ ▷ X) ⊗≫
        (((Yᘁ : C) ⊗ Y) ◁ m ≫ ε_ Y Yᘁ ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((Yᘁ : C) ◁ η_ Y Yᘁ ⊗≫ ε_ Y Yᘁ ▷ (Yᘁ : C)) ▷ X ⊗≫ m := by
      rw [whisker_exchange]; monoidal
    _ = m := by rw [coevaluation_evaluation'']; monoidal

variable [Preadditive C] [MonoidalPreadditive C]

theorem rightAdjointMate_zero : (0 : X ⟶ Y)ᘁ = 0 := by
  simp [rightAdjointMate]

/-- The dual of an object without non-trivial idempotents has none. -/
theorem rightDual_idempotents (h : ∀ e : X ⟶ X, e ≫ e = e → e = 0 ∨ e = 𝟙 X) (e : Xᘁ ⟶ Xᘁ)
    (he : e ≫ e = e) : e = 0 ∨ e = 𝟙 Xᘁ := by
  have hidem : untranspose e ≫ untranspose e = untranspose e := by
    conv_lhs => rw [← untranspose_rightAdjointMate (untranspose e ≫ untranspose e),
      comp_rightAdjointMate, rightAdjointMate_untranspose, he]
  rcases h _ hidem with h' | h'
  · left; rw [← rightAdjointMate_untranspose e, h', rightAdjointMate_zero]
  · right; rw [← rightAdjointMate_untranspose e, h', rightAdjointMate_id]

theorem rightDual_id_ne_zero (h : 𝟙 X ≠ 0) : 𝟙 (Xᘁ) ≠ 0 := fun h' => h <| by
  rw [← untranspose_rightAdjointMate (𝟙 X), rightAdjointMate_id, h', untranspose]
  simp

end Mate

end CatLib.FusionCategory
