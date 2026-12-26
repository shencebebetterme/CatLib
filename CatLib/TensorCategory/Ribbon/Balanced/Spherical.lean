/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Ribbon.Balanced

@[expose] public section
set_option backward.isDefEq.respectTransparency false
/-!
# A ribbon category is spherical

The two traces of the pivotal structure of a ribbon category in terms of the braiding and the
twist, and their equality.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace CatLib.FusionCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The coevaluation of `Xᘁ` is that of `X`, crossed and pushed by the Drinfeld morphism. -/
lemma coevaluation_rightDual_eq (X : C) :
    η_ Xᘁ (Xᘁ)ᘁ = η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ Xᘁ ◁ (drinfeldIso X).hom := by
  refine Eq.trans ?_ (Category.assoc _ _ _)
  exact (CatLib.rightDualIso_coevaluation (BraidedCategory.exactPairing_swap X Xᘁ)
    HasRightDual.exact).symm

end CatLib.FusionCategory

namespace CatLib.ChosenRibbon
universe v u
open FusionCategory
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

variable [RibbonStructure C]

/-- The trace in a ribbon category: twist, cross and close. -/
lemma catTrace_eq {X : C} (f : X ⟶ X) :
    ChosenPivotal.leftTrace f = η_ X Xᘁ ≫ (f ≫ (twist X).hom) ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  have e : (f ≫ (ChosenPivotal.pivotalIso X).hom) =
      (f ≫ (twist X).hom) ≫ (drinfeldIso X).hom := by
    simp [ChosenPivotal.pivotalIso, pivotalCategory, BraidingTwist.toPivotal, FusionCenter.drinfeldNatIso, twist]
  rw [ChosenPivotal.leftTrace_formula, quantumTraceToDoubleDual, leftQuantumTrace, e, comp_whiskerRight, Category.assoc,
    FusionCenter.drinfeldIso_evaluation]

/-- The right trace in a ribbon category: untwist, cross the other way and close. -/
lemma rightCatTrace_eq {X : C} (f : X ⟶ X) :
    ChosenPivotal.rightTrace f =
      η_ X Xᘁ ≫ ((twist X).inv ≫ f) ▷ Xᘁ ≫ (β_ Xᘁ X).inv ≫ ε_ X Xᘁ := by
  have e : (ChosenPivotal.pivotalIso X).inv ≫ f =
      (drinfeldIso X).inv ≫ (twist X).inv ≫ f := by
    simp [ChosenPivotal.pivotalIso, pivotalCategory, BraidingTwist.toPivotal, FusionCenter.drinfeldNatIso, twist]
  rw [ChosenPivotal.rightTrace_formula, inverseQuantumTrace, e, coevaluation_rightDual_eq]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_assoc]
  rw [← BraidedCategory.braiding_inv_naturality_left_assoc]

/-- A double twist turns one crossing in front of the evaluation into the other. -/
lemma double_twist_comp_evaluation (X : C) :
    ((twist X).hom ≫ (twist X).hom) ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ =
      (β_ Xᘁ X).inv ≫ ε_ X Xᘁ := by
  rw [Iso.eq_inv_comp]
  have n := twist_naturality (ε_ X Xᘁ)
  rw [twist_tensorUnit, Iso.refl_hom, Category.comp_id, twist_tensor, twist_rightDual,
    tensorHom_def'] at n
  simp only [Category.assoc] at n
  rw [rightAdjointMate_comp_evaluation, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← BraidedCategory.braiding_naturality_left_assoc] at n
  exact n.symm

/-- The two traces of a ribbon category agree. -/
instance isSpherical : TraceSpherical C where
  out {X} f := by
    change ChosenPivotal.leftTrace f = ChosenPivotal.rightTrace f
    rw [catTrace_eq, rightCatTrace_eq, ← double_twist_comp_evaluation, ← comp_whiskerRight_assoc,
      Category.assoc, twist_naturality_assoc, Iso.inv_hom_id_assoc]

end CatLib.ChosenRibbon
