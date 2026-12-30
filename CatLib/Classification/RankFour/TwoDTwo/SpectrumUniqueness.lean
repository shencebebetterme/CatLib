/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:19:07 +08:00
-/
module

public import CatLib.Classification.RankFour.TwoDTwo.Obstructions.Trivial
public import CatLib.Classification.RankFour.TwoDTwo.Obstructions.Odd
public import CatLib.Classification.RankFour.TwoDTwo.Obstructions.Split
public import CatLib.Classification.RankFour.TwoDTwo.Obstructions.Signed

/-! # Uniqueness of the spectrum in normalized coordinates

The four lists of integral certificates exhaust all ordered spectra
except the standard one. No positivity or choice of a square root is
required.
-/

@[expose] public section
namespace CatLib.RankFour.TwoDTwo.Certificate

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem exclusion : Excluded remaining := by
  have all : remaining = Trivial.codes ++ Odd.codes ++ Split.codes ++ Signed.codes := by
    decide +kernel
  rw [all]
  simp only [List.append_assoc]
  intro i d f u
  exact Trivial.excluded.append (Odd.excluded.append (Split.excluded.append Signed.excluded)) u

end CatLib.RankFour.TwoDTwo.Certificate
