/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:45:17 +08:00
-/
module

public import CatLib.Models.RepS3.Symbols

/-! # Verification of the three associators
The identities are checked coefficient by coefficient before evaluating the
cube root. The checks on all 1-by-1 and 3-by-3 blocks use the same formula.
-/

@[expose] public section
namespace CatLib.RepS3.Symbols
open FSymbol RootTerm

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem pentagonInt : PentagonCheck N numerator 2 := by
  unfold PentagonCheck Check
  decide +kernel

private theorem rows : Rows N numerator invNumerator 2 := by
  unfold Rows Check
  decide +kernel

private theorem columns : Columns N numerator invNumerator 2 := by
  unfold Columns Check
  decide +kernel

theorem pentagon {z : ℂ} (hz : z ^ 3 = 1) : Pentagon (symbol z) :=
  Dihedral.Symbols.pentagon pentagonInt hz (supported z)

theorem isInverse {z : ℂ} (hz : z ^ 3 = 1) : IsInverse N (symbol z) (inverse z) :=
  Dihedral.Symbols.isInverse rows columns hz

theorem coherent {z : ℂ} (hz : z ^ 3 = 1) :
    FusionMat.Coherent N (symbol z) (inverse z) 0 :=
  ⟨supported z, pentagon hz, isInverse hz, normalized z, unit_left, unit_right⟩

end CatLib.RepS3.Symbols
