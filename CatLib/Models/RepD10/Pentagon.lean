/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:12:42 +08:00
-/
module

public import CatLib.Models.RepD10.Symbols

/-! # The dihedral pentagons over the cyclic group ring

We check the integer coefficients for all admissible paths, including the
two-sided inverses. No root is distinguished, so the same calculation
works for the untwisted associator and the four nontrivial marked classes.
-/

@[expose] public section
namespace CatLib.RepD10.Symbols
open FSymbol RootTerm

set_option maxRecDepth 100000
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 6000000

private theorem pentagonInt : PentagonCheck N numerator 2 := by
  unfold PentagonCheck Check
  decide +kernel

private theorem rows : Rows N numerator invNumerator 2 := by
  unfold Rows Check
  decide +kernel

private theorem columns : Columns N numerator invNumerator 2 := by
  unfold Columns Check
  decide +kernel

theorem pentagon {z : ℂ} (hz : z ^ 5 = 1) : Pentagon (symbol z) :=
  Dihedral.Symbols.pentagon pentagonInt hz (supported z)

theorem isInverse {z : ℂ} (hz : z ^ 5 = 1) : IsInverse N (symbol z) (inverse z) :=
  Dihedral.Symbols.isInverse rows columns hz

theorem coherent {z : ℂ} (hz : z ^ 5 = 1) :
    FusionMat.Coherent N (symbol z) (inverse z) 0 :=
  ⟨supported z, pentagon hz, isInverse hz, normalized z, unit_left, unit_right⟩

end CatLib.RepD10.Symbols
