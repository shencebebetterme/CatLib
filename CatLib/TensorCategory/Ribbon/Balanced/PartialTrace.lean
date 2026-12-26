/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Balanced.Pivotal
public import CatLib.TensorCategory.PartialTrace.Families
public import Mathlib.CategoryTheory.Monoidal.Category

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-! # Partial traces in ribbon categories -/

open CategoryTheory MonoidalCategory ExactPairing

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

open RibbonCategory (twist twist_naturality twist_tensor twist_rightDual twist_tensorUnit)

/-- The pivotal isomorphism of a ribbon category. -/
lemma pivotalIso_eq (W : C) :
    ChosenPivotal.pivotalIso W = twist W ≪≫ asIso (drinfeldMorphism W) := rfl

/-- The pivotal evaluation of a ribbon category: twist, cross, evaluate. -/
lemma pivotalEvaluation_eq (W : C) :
    pivotalEvaluation W = (twist W).hom ▷ Wᘁ ≫ (β_ W Wᘁ).hom ≫ ε_ W Wᘁ := by
  rw [← drinfeldMorphism_whiskerRight_comp_evaluation]
  simp [pivotalEvaluation, pivotalIso_eq]

/-- Closing up a crossing gives the twist. -/
lemma rightPartialTrace_braiding (V : C) :
    rightPartialTrace V (β_ V V).hom = (twist V).hom := by
  have n := BraidedCategory.braiding_naturality_right V (η_ V Vᘁ)
  rw [BraidedCategory.braiding_tensor_right_hom, braiding_tensorUnit_right] at n
  calc
    rightPartialTrace V (β_ V V).hom
      = 𝟙 _ ⊗≫ V ◁ η_ V Vᘁ ⊗≫ ((β_ V V).hom ≫ V ◁ (twist V).hom) ▷ Vᘁ ⊗≫
          V ◁ ((β_ V Vᘁ).hom ≫ ε_ V Vᘁ) ⊗≫ 𝟙 _ := by
        rw [rightPartialTrace_eq, pivotalEvaluation_eq]; monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ η_ V Vᘁ ≫ (twist V).hom ▷ (V ⊗ Vᘁ)) ⊗≫ (β_ V V).hom ▷ Vᘁ ⊗≫
          V ◁ (β_ V Vᘁ).hom ⊗≫ V ◁ ε_ V Vᘁ ⊗≫ 𝟙 _ := by
        rw [← BraidedCategory.braiding_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ (twist V).hom ▷ 𝟙_ C ⊗≫ (V ◁ η_ V Vᘁ ⊗≫ (β_ V V).hom ▷ Vᘁ ⊗≫
          V ◁ (β_ V Vᘁ).hom) ⊗≫ V ◁ ε_ V Vᘁ ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (twist V).hom ▷ 𝟙_ C ⊗≫ (η_ V Vᘁ ▷ V ⊗≫ V ◁ ε_ V Vᘁ) ⊗≫ 𝟙 _ := by
        have n' : V ◁ η_ V Vᘁ ⊗≫ (β_ V V).hom ▷ Vᘁ ⊗≫ V ◁ (β_ V Vᘁ).hom =
            𝟙 _ ⊗≫ η_ V Vᘁ ▷ V ⊗≫ 𝟙 _ := by
          calc
            _ = 𝟙 _ ⊗≫ (V ◁ η_ V Vᘁ ≫ (α_ V V Vᘁ).inv ≫ (β_ V V).hom ▷ Vᘁ ≫
                  (α_ V V Vᘁ).hom ≫ V ◁ (β_ V Vᘁ).hom ≫ (α_ V Vᘁ V).inv) ⊗≫ 𝟙 _ := by
              monoidal
            _ = _ := by rw [n]; monoidal
        rw [n']; monoidal
    _ = (twist V).hom := by
        rw [evaluation_coevaluation'']; monoidal

end CatLib.FusionCategory
