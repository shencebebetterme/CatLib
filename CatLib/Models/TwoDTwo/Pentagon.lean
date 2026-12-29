/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:41:38 +08:00
-/
module

public import CatLib.Models.TwoDTwo.Translation
public import CatLib.Models.TwoDTwo.Representatives

/-! # Pentagon for all 2D2 labels

Successively remove powers of α from the rightmost input, then the
preceding one, and so on. At each step the preceding input may be
flipped, while the labels already normalized are unchanged.
-/

@[expose] public section
namespace CatLib.TwoDTwo
open FusionMultiplicity Translation

def orbit (a : Label) : Fin 2 := if a.val < 2 then 0 else 1

def parity (a : Label) : Bool := a.val % 2 == 1

theorem normalize : ∀ a, action.edge (parity a) false a = standard (orbit a) := by
  decide +kernel

/-- All 54,528 equations with the original label and slot order. -/
theorem pentagon : symbols.Pentagon :=
  action.of_orbits signs false standard (fun _ => rfl)
    (fun a => ⟨_,_,normalize a⟩) Translation.first second third last representatives

end CatLib.TwoDTwo
