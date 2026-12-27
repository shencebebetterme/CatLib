/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Retracts of objects with duals in a finite semisimple linear Gray monoid have duals.
-/
public import CatLib.CategoryTheory.Monoidal.MulOpposite
public import CatLib.TwoCategory.Classification.Multifusion
public import CatLib.TwoCategory.Classification.Gray.Classes
public import CatLib.TwoCategory.RetractPairing

@[expose] public section
/-!
# Retracts of objects with duals

A linear Gray monoid whose 2-category is finite semisimple is rigid if the identity of every object
is a retract of a composite through an object with duals.

## Main results

* `CatLib.HigherCategory.MultifusionClassification.hasDuals_of_retracts`: the statement.
-/

universe u

open CategoryTheory Bicategory CatLib.TwoCategory StatementNotions

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type u} [Field k]

/-- **A finite semisimple linear Gray monoid in which every object is a retract of one with duals is
rigid.** -/
theorem hasDuals_of_retracts [IsAlgClosed k] [CharZero k] {D : LinearGrayCat.{u, u} k (Fin 1)}
    (hD : IsFiniteSemisimpleTwoCategory (D.hom 0 0).Obj k)
    (h : ∀ y : D.hom 0 0, ∃ (x : D.hom 0 0) (l : y ⟶ x) (r : x ⟶ y),
      Nonempty (Retract (𝟙 y) (l ≫ r)) ∧ (∃ z, D.IsDualPair x z) ∧ ∃ z, D.IsDualPair z x) :
    D.HasDuals := by
  intro i j y
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  obtain ⟨x, l, r, ⟨s⟩, ⟨z, hz⟩, z', hz'⟩ := h y
  constructor
  · let := monoidalClasses D 0
    obtain ⟨R, hR⟩ := exists_exactPairing_of_retract hD
      (fun X => ⟨(D.right X).toPseudofunctor, (D.right X).isLinear,
        fun _ => Iso.refl _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩)
      l r s ⟨_, (isDualPair_iff D).1 hz⟩
    exact ⟨R.as, (isDualPair_iff D).2 hR⟩
  · let M := monoidalClasses D 0
    let := MonoidalCategory.mulOpposite (HomotopyOneCategory (D.hom 0 0))
    obtain ⟨P⟩ := (isDualPair_iff D).1 hz'
    obtain ⟨R, ⟨Q⟩⟩ := exists_exactPairing_of_retract hD
      (fun X => ⟨(D.left X).toPseudofunctor, (D.left X).isLinear,
        fun _ => Iso.refl _, fun _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩)
      l r s ⟨_, ⟨⟨P.coevaluation', P.evaluation', P.evaluation_coevaluation',
        P.coevaluation_evaluation'⟩⟩⟩
    exact ⟨R.as, (isDualPair_iff D).2 ⟨@ExactPairing.mk _ _ M _ _ Q.coevaluation' Q.evaluation'
      Q.evaluation_coevaluation' Q.coevaluation_evaluation'⟩⟩

end CatLib.HigherCategory.MultifusionClassification
