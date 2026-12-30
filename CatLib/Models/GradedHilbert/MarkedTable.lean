/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:39:53 +08:00
-/
module

public import CatLib.Models.GradedHilbert.UnitaryFusion
public import CatLib.FusionCategory.Grothendieck.MarkedTable
public import CatLib.FusionCategory.Grothendieck.UnitaryRealization

/-! # Transporting a based-ring identification to a unitary model

The original numbering is transported along the inverse of the
model's defining linear tensor equivalence. No assumption on table
automorphisms is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionTable.Laws
open CategoryTheory
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {t : FusionTable n} {u d} (h : t.Laws u d)
    {C : Type*} [Category* C] [FusionCategory ℂ C]
    (Q : Categorification h.basedRingData ℂ C) (V : GradedHilbert.UnitaryModel C)

/-- Transport the identification to the Hilbert presentation. -/
def unitaryMarking : Categorification h.basedRingData ℂ V.Category := by
  let E := V.tensorEquivalence
  let := E.inverseMonoidal
  let : E.symm.functor.Additive := inferInstanceAs E.inverse.Additive
  let : E.symm.functor.Linear ℂ := inferInstanceAs (E.inverse.Linear ℂ)
  let : E.symm.functor.Monoidal := inferInstanceAs E.inverse.Monoidal
  exact h.mapMarking Q E.symm

theorem unitary_indices :
    (h.unitaryMarking Q V).indices =
      Q.indices.trans (SimpleClass.equivOfEquivalence V.tensorEquivalence.symm) := rfl

theorem unitary_table : categoryTable ℂ (h.unitaryMarking Q V).indices = t :=
  h.marking_table _

def unitaryRealization : UnitaryRealization.{1, 0} h :=
  @UnitaryRealization.mk _ _ _ _ h ⟨V.Category, h.unitaryMarking Q V⟩
    (inferInstanceAs (CStarCategory V.Category)) (inferInstanceAs (UnitaryMonoidalCategory V.Category))

end CatLib.FusionTable.Laws
