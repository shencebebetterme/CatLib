/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Uniqueness of comparison isomorphisms for exact pairings -/

@[expose] public section
open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- For any two choices of right dual, the comparison isomorphism intertwines evaluation. -/
theorem rightDualIso_evaluation {X Y Z : C} (p : ExactPairing X Y) (q : ExactPairing X Z) :
    (rightDualIso p q).hom ▷ X ≫ q.evaluation' = p.evaluation' := by
  have eq := @rightAdjointMate_comp_evaluation C _ _ X X
    (@HasRightDual.mk C _ _ X Z q) (@HasRightDual.mk C _ _ X Y p) (𝟙 X)
  change (rightDualIso p q).hom ▷ X ≫ q.evaluation' = Y ◁ 𝟙 X ≫ p.evaluation' at eq
  simpa using eq

/-- For any two choices of right dual, the comparison isomorphism intertwines coevaluation. -/
theorem rightDualIso_coevaluation {X Y Z : C} (p : ExactPairing X Y) (q : ExactPairing X Z) :
    p.coevaluation' ≫ X ◁ (rightDualIso p q).hom = q.coevaluation' := by
  have eq := @coevaluation_comp_rightAdjointMate C _ _ X X
    (@HasRightDual.mk C _ _ X Z q) (@HasRightDual.mk C _ _ X Y p) (𝟙 X)
  change p.coevaluation' ≫ X ◁ (rightDualIso p q).hom = q.coevaluation' ≫ 𝟙 X ▷ Z at eq
  simpa using eq

/-- If `p,q` are two right pairings for `X`, their canonical comparison is the unique
isomorphism carrying the coevaluation of `p` to that of `q`. It also carries evaluation
to evaluation by `rightDualIso_evaluation`. -/
theorem rightDualIso_unique {X Y Z : C}
    (p : ExactPairing X Y) (q : ExactPairing X Z) (e : Y ≅ Z)
    (cup : p.coevaluation' ≫ X ◁ e.hom = q.coevaluation') : e = rightDualIso p q := by
  let _ := p
  have equalCups : η_ X Y ≫ X ◁ e.hom = η_ X Y ≫ X ◁ (rightDualIso p q).hom :=
    cup.trans (rightDualIso_coevaluation p q).symm
  apply Iso.ext
  apply (cancel_epi (ρ_ Y).hom).mp
  simpa only [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] using
    congrArg (tensorLeftHomEquiv (𝟙_ C) X Y Z).symm equalCups

/-- For two right duals of `X`, a unique isomorphism preserves both cups and caps
(EGNO 2.10.5). The cup alone determines its underlying morphism. -/
theorem existsUnique_rightDualIso {X Y Z : C} (p : ExactPairing X Y) (q : ExactPairing X Z) :
    ∃! e : Y ≅ Z, p.coevaluation' ≫ X ◁ e.hom = q.coevaluation' ∧
      e.hom ▷ X ≫ q.evaluation' = p.evaluation' :=
  ⟨rightDualIso p q, ⟨rightDualIso_coevaluation p q, rightDualIso_evaluation p q⟩,
    fun e h => rightDualIso_unique p q e h.1⟩

/-- For two left duals of `X`, a unique isomorphism preserves both cups and caps. -/
theorem existsUnique_leftDualIso {X Y Z : C} (p : ExactPairing Y X) (q : ExactPairing Z X) :
    ∃! e : Y ≅ Z, p.coevaluation' ≫ e.hom ▷ X = q.coevaluation' ∧
      X ◁ e.hom ≫ q.evaluation' = p.evaluation' := by
  have hc := @coevaluation_comp_leftAdjointMate C _ _ X X (@HasLeftDual.mk C _ _ X Z q) (@HasLeftDual.mk C _ _ X Y p) (𝟙 X)
  change p.coevaluation' ≫ (leftDualIso p q).hom ▷ X = q.coevaluation' ≫ Z ◁ 𝟙 X at hc
  have he := @leftAdjointMate_comp_evaluation C _ _ X X (@HasLeftDual.mk C _ _ X Z q) (@HasLeftDual.mk C _ _ X Y p) (𝟙 X)
  change X ◁ (leftDualIso p q).hom ≫ q.evaluation' = 𝟙 X ▷ Y ≫ p.evaluation' at he
  have hc' : p.coevaluation' ≫ (leftDualIso p q).hom ▷ X = q.coevaluation' := by simpa using hc
  let := p
  let eq := (tensorRightHomEquiv (𝟙_ C) Y X Z).symm
  have cup (f : Y ⟶ Z) : eq (p.coevaluation' ≫ f ▷ X) = (λ_ Y).hom ≫ f :=
    tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight f
  refine ⟨leftDualIso p q, ⟨hc', by simpa using he⟩, ?_⟩
  intro e h
  apply Iso.ext
  apply (cancel_epi (λ_ Y).hom).mp
  rw [← cup, ← cup, h.1, hc']

end CatLib
