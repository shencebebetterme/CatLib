/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:13:17 +08:00
-/
module

public import CatLib.Models.SlTwo.AdjointSix.Solution

/-! # Moving the vacuum channel to the other non-invertible label -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointSix

theorem Admissible.other_vacuum {F : Symbol} (h : Admissible F) (p : Pivots F) :
    F 3 3 3 3 0 0 = F 2 2 2 2 0 0 := by
  have s := scalarBlocks h p
  have a := (h.solution p).a
  have b : F 3 2 2 3 1 0 = F 2 2 2 2 0 0 := by
    simpa [h.right 1 2 3,p.p122130,h.mid 1 2 3] using h.path 1 2 2 2 3 3 1 0 2 0
  have c : F 2 3 2 3 1 1 = F 2 2 2 2 0 0 := by
    simpa [b,h.right 2 1 3,p.p212133,p.p122130] using (h.path 2 1 2 2 3 3 1 0 1 3).symm
  have d : F 2 3 3 2 1 0 = F 2 2 2 2 0 0 := by
    simpa [p.p121233,c,s.c211230,s.c321013] using h.path 2 3 2 1 2 1 3 3 0 1
  simpa [h.right 1 2 3,p.p123031,s.c113302,a,d] using h.path 1 2 3 3 3 3 0 0 2 1

end CatLib.RankFour.AdjointSix
