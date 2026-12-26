/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Exact pairings in the Drinfeld center

The two triangle identities are detected on the underlying objects.
A prescribed pairing lifts once its cup and cap commute with the crossings.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Center
open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Lift a pairing whose two structure maps are central. -/
@[instance_reducible] def liftPairing (X Y : Center C) (e : ExactPairing X.1 Y.1)
    (cup : ∀ U : C, e.coevaluation' ▷ U ≫ ((X ⊗ Y).2.β U).hom =
      ((𝟙_ (Center C)).2.β U).hom ≫ U ◁ e.coevaluation')
    (cap : ∀ U : C, e.evaluation' ▷ U ≫ ((𝟙_ (Center C)).2.β U).hom =
      ((Y ⊗ X).2.β U).hom ≫ U ◁ e.evaluation') :
    ExactPairing X Y where
  coevaluation' := ⟨e.coevaluation', cup⟩
  evaluation' := ⟨e.evaluation', cap⟩
  coevaluation_evaluation' := by
    apply Center.ext
    simpa only [comp_f, whiskerLeft_f, whiskerRight_f, associator_inv_f,
      rightUnitor_hom_f, leftUnitor_inv_f] using! e.coevaluation_evaluation'
  evaluation_coevaluation' := by
    apply Center.ext
    simpa only [comp_f, whiskerLeft_f, whiskerRight_f, associator_hom_f,
      leftUnitor_hom_f, rightUnitor_inv_f] using! e.evaluation_coevaluation'

/-- Forget the crossings without changing either structure map. -/
@[instance_reducible] def forgetPairing (X Y : Center C) [e : ExactPairing X Y] :
    ExactPairing ((forget C).obj X) ((forget C).obj Y) where
  coevaluation' := e.coevaluation'.f
  evaluation' := e.evaluation'.f
  coevaluation_evaluation' := by
    simpa only [comp_f, whiskerLeft_f, whiskerRight_f, associator_inv_f,
      rightUnitor_hom_f, leftUnitor_inv_f] using! congrArg Hom.f e.coevaluation_evaluation'
  evaluation_coevaluation' := by
    simpa only [comp_f, whiskerLeft_f, whiskerRight_f, associator_hom_f,
      leftUnitor_hom_f, rightUnitor_inv_f] using! congrArg Hom.f e.evaluation_coevaluation'

end CategoryTheory.Center
