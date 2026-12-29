/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:53:30 +08:00
-/
module

public import CatLib.Classification.RealizedRules
public import CatLib.Models.RankFive.Verification

/-! # The seventeen rank-five tables as entries in the fusion-rule catalogue -/

@[expose] public section
namespace CatLib.RankFive
open FusionTable

def entry (m : Model) : Entry := .ofLaws (table_laws m)

theorem entries_separated : Entry.Separated entry :=
  fun _ _ h => eq_of_isomorphic h

end CatLib.RankFive
