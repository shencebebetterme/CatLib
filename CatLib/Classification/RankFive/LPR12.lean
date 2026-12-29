/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:14:11 +08:00
-/
module

public import CatLib.Classification.RankFive.LPR12.Recognition
public import CatLib.Models.RankFive.LPR12Unitary
public import CatLib.FusionCategory.FSymbol.Five.UnitaryPhase

/-!
# The two tensor categories with the LPR12 fusion rules

An order-two modification of the level-four model and its complex
conjugate exhaust the categories. The two tensor classes are distinct
and both admit unitary representatives, even with the labels retained.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.LPR12
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {X : Type*} [Category* X] [FusionCategory ℂ X]
    (e : Fin 5 ≃ SimpleClass X) (h : categoryTable ℂ e = table .lpr12)
include h

/-- Model recognition also holds outside the universe of the two representatives. -/
theorem models :
    TensorCategory.IsTensorEquivalent ℂ X Category ∨
      TensorCategory.IsTensorEquivalent ℂ X (realization.conjugate starRingAut).C := by
  let Q := realization.conjugate starRingAut
  have eq := binary.tensorInvariant_star realization
  rcases eq_or_eq_neg_of_sq_eq_sq _ _
    ((binary.parameter_sq e h).trans (binary.tensorInvariant_sq realization).symm) with p|p
  · exact .inl ((binary.tensor_iff e h realization.labels realization.table_eq).mpr p)
  · exact .inr ((binary.tensor_iff e h Q.labels Q.table_eq).mpr (p.trans eq.symm))

theorem unitarizable :
    ∃ (U : Type 1) (_ : CategoryTheory.Category.{0} U) (_ : UnitaryFusionCategory U)
      (l : Fin 5 ≃ SimpleClass U), categoryTable ℂ l = table .lpr12 ∧
      ∃ E : X ≌ U, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
        ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (l i).rep) := by
  let := Hilbert.unitary
  exact binary.unitarizable e h Hilbert.labels Hilbert.categoryTable_eq

end CatLib.RankFive.LPR12
