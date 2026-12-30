/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 12:01:29 +08:00
-/
module

public import CatLib.Classification.RankFour.IzumiXu.Double.Certificate

/-! # A common combination for the two pairings with rotation exponents (1, 1)

The elimination steps and the resulting rows differ between pairings.
The final integral combination of those rows is the same. Each
certificate still checks its own substitutions and quadratic identity.
-/

@[expose] public section
namespace CatLib.IzumiXu.Classification.Double
open Ninth

/-- The four weights used after elimination in either pairing. -/
def pairedRotation : Combination :=
  ⟨8,
   [(((0,0),(0,1),(0,0),(1,1)),((0,-1),0,0)),(((0,0),(0,0),(0,0),(0,0)),((-1,-1),0,0)),
    (((0,0),(0,1),(0,0),(0,1)),((-1,-1),0,0)),(((0,0),(0,0),(0,0),(1,0)),((0,-1),0,0))]⟩

end CatLib.IzumiXu.Classification.Double
