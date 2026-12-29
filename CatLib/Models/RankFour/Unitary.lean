/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:05:02 +08:00
-/
module

public import CatLib.Models.GradedHilbert.UnitaryFusion
public import CatLib.Models.RankFour.Membership
public import CatLib.FusionCategory.Grothendieck.MarkedTable

/-! # Transport of the rank-four identification to a unitary model -/

@[expose] public section
namespace CatLib.RankFour.Model.Represents
open CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] {m : Model}

/-- A unitary tensor model has the same based ring, with the basis
transported along its defining linear tensor equivalence. -/
theorem unitary (rep : m.Represents C) (V : GradedHilbert.UnitaryModel C) :
    m.Represents V.Category := by
  obtain ⟨Q⟩ := rep
  let E := V.tensorEquivalence
  let := E.inverseMonoidal
  let : E.symm.functor.Additive := inferInstanceAs E.inverse.Additive
  let : E.symm.functor.Linear ℂ := inferInstanceAs (E.inverse.Linear ℂ)
  let : E.symm.functor.Monoidal := inferInstanceAs E.inverse.Monoidal
  exact ⟨m.table_laws.mapMarking Q E.symm⟩

end CatLib.RankFour.Model.Represents
