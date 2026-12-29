/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:17:40 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticProfileSearch
import all Mathlib.Data.List.Sort

/-! # Kernel verification of quartic ratios of trace thirteen

These are independent branches of the finite check in §3.5 of
Dong–Palcoux–Plessis, *Grothendieck rings of complex fusion categories:
rank 4* (v2). Each branch computes the two counts together with its
surviving profiles by exact integer and rational arithmetic.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticProfiles

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem trace13 : census (polynomialsAt 13) = (30,76,[⟨⟨13,36,13,1⟩,5,39⟩]) := by
  decide +kernel

end CatLib.RankFour.QuarticProfiles
