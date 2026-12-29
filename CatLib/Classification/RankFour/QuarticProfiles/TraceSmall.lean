/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:17:40 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticProfileSearch
import all Mathlib.Data.List.Sort

/-! # Kernel verification of quartic ratios of trace five through ten

These are independent branches of the finite check in §3.5 of
Dong–Palcoux–Plessis, *Grothendieck rings of complex fusion categories:
rank 4* (v2). Each branch computes the two counts together with its
surviving profiles by exact integer and rational arithmetic.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticProfiles

set_option maxRecDepth 40000
set_option maxHeartbeats 0

theorem trace5 : census (polynomialsAt 5) = (0,0,[]) := by
  decide +kernel

theorem trace6 : census (polynomialsAt 6) = (0,0,[]) := by
  decide +kernel

theorem trace7 : census (polynomialsAt 7) = (2,10,[]) := by
  decide +kernel

theorem trace8 : census (polynomialsAt 8) = (7,31,[⟨⟨8,16,8,1⟩,3,14⟩]) := by
  decide +kernel

theorem trace9 : census (polynomialsAt 9) = (8,24,[]) := by
  decide +kernel

theorem trace10 : census (polynomialsAt 10) = (20,74,[⟨⟨10,21,10,1⟩,4,27⟩]) := by
  decide +kernel

end CatLib.RankFour.QuarticProfiles
