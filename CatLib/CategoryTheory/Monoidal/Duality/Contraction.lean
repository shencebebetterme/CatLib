/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:53:54 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.PerfectEvaluation
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Contraction against the cup of an exact pairing -/

@[expose] public section
noncomputable section
namespace CatLib.Contraction
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C} (p : ExactPairing X Y)

def first (f : X ⟶ 𝟙_ C) : 𝟙_ C ⟶ Y :=
  p.coevaluation' ≫ f ▷ Y ≫ (λ_ Y).hom

def second (f : Y ⟶ 𝟙_ C) : 𝟙_ C ⟶ X :=
  p.coevaluation' ≫ X ◁ f ≫ (ρ_ X).hom

theorem first_eval (f : X ⟶ 𝟙_ C) :
    first p f ▷ X ≫ p.evaluation' = (λ_ X).hom ≫ f := by
  let := p
  refine Eq.trans ?_ (tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := Y) f)
  change (η_ X Y ≫ f ▷ Y ≫ (λ_ Y).hom) ▷ X ≫ ε_ X Y =
    (η_ X Y ≫ f ▷ Y) ▷ X ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ X Y ≫ (ρ_ _).hom
  monoidal

theorem second_eval (f : Y ⟶ 𝟙_ C) :
    Y ◁ second p f ≫ p.evaluation' = (ρ_ Y).hom ≫ f := by
  let := p
  refine Eq.trans ?_ (tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft (Y := X) f)
  change Y ◁ (η_ X Y ≫ X ◁ f ≫ (ρ_ X).hom) ≫ ε_ X Y =
    Y ◁ (η_ X Y ≫ X ◁ f) ≫ (α_ _ _ _).inv ≫ ε_ X Y ▷ _ ≫ (λ_ _).hom
  monoidal

section
variable [BraidedCategory C]

/-- Braided closure with respect to a specified dual. -/
def closure (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  p.coevaluation' ≫ f ▷ Y ≫ (β_ X Y).hom ≫ p.evaluation'

theorem closure_independent {Z : C} (q : ExactPairing X Z) (f : X ⟶ X) :
    closure p f = closure q f := by
  let l : HasRightDual X := { rightDual := Y, exact := p }
  let r : HasRightDual X := { rightDual := Z, exact := q }
  let t : Z ⟶ Y := @rightAdjointMate C _ _ X X l r (𝟙 X)
  have h : q.coevaluation' ≫ X ◁ t = p.coevaluation' := by
    have e := @coevaluation_comp_rightAdjointMate C _ _ X X l r (𝟙 X)
    rw [id_whiskerRight,comp_id] at e
    exact e
  have b : t ▷ X ≫ p.evaluation' = q.evaluation' := by
    have e := @rightAdjointMate_comp_evaluation C _ _ X X l r (𝟙 X)
    rw [whiskerLeft_id,id_comp] at e
    exact e
  unfold closure
  rw [← h,← b,assoc,whisker_exchange_assoc,BraidedCategory.braiding_naturality_right_assoc]

end
end CatLib.Contraction
