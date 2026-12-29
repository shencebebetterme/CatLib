/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:16:37 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.TableRingEquiv

/-! # Catalog entries for fusion rules

Each entry packages the multiplication, unit and duality with their laws,
independently of any choice of a tensor or braided categorification.
-/

@[expose] public section
namespace CatLib

/-- A numbered fusion table together with the unit, dual and ring laws. -/
structure FusionTable.Entry where
  rank : ℕ
  table : FusionTable rank
  unit : Fin rank
  dual : Fin rank → Fin rank
  laws : table.Laws unit dual

def FusionTable.Entry.ofLaws {n : ℕ} {t : FusionTable n} {u d} (h : t.Laws u d) :
    FusionTable.Entry :=
  ⟨n, t, u, d, h⟩

end CatLib
