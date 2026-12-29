/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:14:34 +08:00
-/
module

public import CatLib.Classification.RankFive.Lpr24.Invariant
public import CatLib.FusionCategory.FSymbol.Five.UnitaryPhase
public import CatLib.FusionCategory.Grothendieck.EquivalentTables
public import CatLib.Models.RankFive.Lpr24.Unitary

/-!
# The two tensor classes of the LPR24 ring

The non-self-dual rank-five rule of dimension 24 has exactly two complex
tensor classes. The two phases are conjugate and both admit unitary
models. In either category the transposition of the two three-dimensional
simples lifts to an actual linear tensor autoequivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Lpr24
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

abbrev TensorModel := FusionTable.Realization.{1,0,0} ℂ (table_laws .lpr24)

abbrev tensorRel : Setoid TensorModel := FusionTable.Realization.tensorSetoid ℂ _

theorem tensor_classification :
    ClassifiedBy tensorRel invariant.tensorInvariant (fun z => z ^ 2 = -1) :=
  invariant.tensor_classification realization

theorem card_tensor : Nat.card (Quotient tensorRel) = 2 :=
  invariant.card_tensor realization

theorem two_models :
    ¬ tensorRel.r realization (realization.conjugate starRingAut) ∧
      ∀ P, tensorRel.r P realization ∨ tensorRel.r P (realization.conjugate starRingAut) :=
  ⟨invariant.not_equivalent_conjugate realization,invariant.equivalent_or_conjugate realization⟩

variable {X Y : Type*} [Category* X] [FusionCategory ℂ X] [Category* Y] [FusionCategory ℂ Y]
  (e : Label ≃ SimpleClass X) (he : categoryTable ℂ e = RankFive.table .lpr24)
  (f : Label ≃ SimpleClass Y)

include he

/-- The same criterion works in arbitrary universes, with or without marking. -/
theorem tensor_iff (hf : categoryTable ℂ f = RankFive.table .lpr24) :
    TensorCategory.IsTensorEquivalent ℂ X Y ↔
      invariant.parameter e he = invariant.parameter f hf :=
  invariant.tensor_iff e he f hf

theorem unitarizable :
    ∃ (U : Type 1) (_ : CategoryTheory.Category.{0} U) (_ : UnitaryFusionCategory U)
      (l : Label ≃ SimpleClass U), categoryTable ℂ l = RankFive.table .lpr24 ∧
      ∃ E : X ≌ U, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
        ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (l i).rep) :=
  invariant.unitarizable (Y := unitaryModel.Category) e he
    unitaryRealization.identification.indices unitary_table

/-- The order-two symmetry of the table really acts by tensor equivalences. -/
theorem exchange :
    ∃ E : X ≌ X, E.functor.Linear ℂ ∧ Nonempty E.functor.Monoidal ∧
      ∀ i, Nonempty (E.functor.obj (e i).rep ≅ (e (Equiv.swap 3 4 i)).rep) := by
  let p := Equiv.swap (3 : Label) 4
  have ht : categoryTable ℂ (p.trans e) = RankFive.table .lpr24 := by
    funext a b c
    change categoryTable ℂ e (p a) (p b) (p c) = _
    rw [he]
    exact (by decide +kernel : ∀ a b c, RankFive.table .lpr24
      (Equiv.swap 3 4 a) (Equiv.swap 3 4 b) (Equiv.swap 3 4 c) = RankFive.table .lpr24 a b c) a b c
  exact (invariant.tensor_marked_iff e he _ ht).mpr (invariant.parameter_independent e he _ ht)

/-- Despite identical dimensions, no realization is tensor equivalent to a
realization of the ordinary representation ring of the symmetric group. -/
theorem distinct_repS4 (hf : categoryTable ℂ f = RankFive.table .repS4) :
    ¬ TensorCategory.IsTensorEquivalent ℂ X Y := by
  rw [TensorCategory.isTensorEquivalent_iff]
  rintro ⟨E,m,a,l⟩
  have w := categoryTable_of_equivalence (k := ℂ) E e
  have h : (RankFive.table .lpr24).Isomorphic (RankFive.table .repS4) := by
    rw [← he,← hf,← w]
    exact (categoryTable_relabels ℂ _).trans (categoryTable_relabels ℂ f).symm
  exact (by decide : Model.lpr24 ≠ Model.repS4) (eq_of_isomorphic h)

end CatLib.RankFive.Lpr24
