/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:03:47 +08:00
-/
module

public import CatLib.Models.RepD14.Gauge
public import CatLib.Models.Dihedral.Symbols

/-! # Recoupling matrices of the dihedral rule

In the twenty-four-pivot gauge every coefficient is half an integer times a
power of a seventh root. A trivalent channel with doublet intermediate
object contributes a factor of two when passing to the inverse matrix.
-/

@[expose] public section
namespace CatLib.RepD14.Symbols
open FSymbol

abbrev Term := RootTerm 7

/-- Twice the entry on an admissible path. The boundary with a unit
has value two, as do the twenty-four pivots. -/
def onPath (a b c t x y : Label) : Term :=
  match a.val, b.val, c.val, t.val, x.val, y.val with
  | 1,2,2,3,_,_ => ⟨-2,0⟩
  | 1,2,3,2,_,_ => ⟨-2,0⟩
  | 1,2,4,4,_,_ => ⟨-2,0⟩
  | 1,3,2,_,_,_ => ⟨-2,0⟩
  | 1,3,3,0,_,_ => ⟨-2,0⟩
  | 1,3,3,1,_,_ => ⟨-2,0⟩
  | 1,3,4,3,_,_ => ⟨-2,0⟩
  | 1,4,2,_,_,_ => ⟨-2,0⟩
  | 1,4,4,_,_,_ => ⟨-2,0⟩
  | 2,1,2,3,_,_ => ⟨-2,0⟩
  | 2,1,3,2,_,_ => ⟨-2,0⟩
  | 2,1,4,4,_,_ => ⟨-2,0⟩
  | 2,2,2,2,0,0 => ⟨1,0⟩
  | 2,2,2,2,0,1 => ⟨1,0⟩
  | 2,2,2,2,1,0 => ⟨1,0⟩
  | 2,2,2,2,1,1 => ⟨1,0⟩
  | 2,2,2,2,1,3 => ⟨-2,0⟩
  | 2,2,2,2,3,0 => ⟨1,0⟩
  | 2,2,2,2,3,1 => ⟨-1,0⟩
  | 2,2,2,2,3,3 => ⟨0,0⟩
  | 2,2,3,3,1,2 => ⟨-2,0⟩
  | 2,2,4,2,_,_ => ⟨2,4⟩
  | 2,2,4,4,1,4 => ⟨-2,0⟩
  | 2,3,1,4,_,_ => ⟨-2,0⟩
  | 2,3,2,1,_,_ => ⟨-2,0⟩
  | 2,3,2,3,2,2 => ⟨0,0⟩
  | 2,3,2,3,4,2 => ⟨2,6⟩
  | 2,3,2,3,4,4 => ⟨0,0⟩
  | 2,3,2,4,_,_ => ⟨2,1⟩
  | 2,3,3,2,2,0 => ⟨1,0⟩
  | 2,3,3,2,2,1 => ⟨1,0⟩
  | 2,3,3,2,4,0 => ⟨1,0⟩
  | 2,3,3,2,4,1 => ⟨-1,0⟩
  | 2,3,3,3,_,_ => ⟨2,4⟩
  | 2,3,4,0,_,_ => ⟨2,4⟩
  | 2,3,4,1,_,_ => ⟨-2,4⟩
  | 2,3,4,3,_,_ => ⟨2,3⟩
  | 2,4,1,_,_,_ => ⟨-2,0⟩
  | 2,4,2,2,_,_ => ⟨2,1⟩
  | 2,4,2,4,3,3 => ⟨0,0⟩
  | 2,4,2,4,3,4 => ⟨2,6⟩
  | 2,4,2,4,4,4 => ⟨0,0⟩
  | 2,4,3,1,_,_ => ⟨-2,0⟩
  | 2,4,3,4,_,_ => ⟨2,3⟩
  | 2,4,4,2,3,0 => ⟨1,3⟩
  | 2,4,4,2,3,1 => ⟨-1,3⟩
  | 2,4,4,2,4,0 => ⟨1,0⟩
  | 2,4,4,2,4,1 => ⟨1,0⟩
  | 3,1,2,4,_,_ => ⟨-2,0⟩
  | 3,1,3,0,_,_ => ⟨-2,0⟩
  | 3,1,3,1,_,_ => ⟨-2,0⟩
  | 3,1,4,3,_,_ => ⟨-2,0⟩
  | 3,2,1,_,_,_ => ⟨-2,0⟩
  | 3,2,2,3,2,0 => ⟨1,0⟩
  | 3,2,2,3,2,1 => ⟨1,0⟩
  | 3,2,2,3,4,0 => ⟨1,6⟩
  | 3,2,2,3,4,1 => ⟨-1,6⟩
  | 3,2,2,4,_,_ => ⟨2,1⟩
  | 3,2,3,2,2,2 => ⟨0,0⟩
  | 3,2,3,2,2,4 => ⟨2,3⟩
  | 3,2,3,2,4,4 => ⟨0,0⟩
  | 3,2,3,3,_,_ => ⟨2,4⟩
  | 3,2,4,0,_,_ => ⟨2,1⟩
  | 3,2,4,1,_,_ => ⟨-2,1⟩
  | 3,2,4,2,_,_ => ⟨2,3⟩
  | 3,3,2,2,0,4 => ⟨2,3⟩
  | 3,3,2,2,1,4 => ⟨-2,3⟩
  | 3,3,2,3,_,_ => ⟨2,1⟩
  | 3,3,2,4,_,_ => ⟨2,6⟩
  | 3,3,3,3,0,0 => ⟨1,0⟩
  | 3,3,3,3,0,1 => ⟨1,0⟩
  | 3,3,3,3,1,0 => ⟨-1,0⟩
  | 3,3,3,3,1,1 => ⟨-1,0⟩
  | 3,3,3,3,4,0 => ⟨1,0⟩
  | 3,3,3,3,4,1 => ⟨-1,0⟩
  | 3,3,3,3,4,4 => ⟨0,0⟩
  | 3,3,4,2,_,_ => ⟨2,4⟩
  | 3,3,4,4,0,2 => ⟨2,3⟩
  | 3,3,4,4,1,2 => ⟨2,3⟩
  | 3,3,4,4,1,3 => ⟨-2,0⟩
  | 3,4,1,2,_,_ => ⟨-2,0⟩
  | 3,4,2,0,_,_ => ⟨2,5⟩
  | 3,4,2,1,_,_ => ⟨-2,5⟩
  | 3,4,2,2,_,_ => ⟨2,4⟩
  | 3,4,2,3,_,_ => ⟨2,3⟩
  | 3,4,2,4,_,_ => ⟨2,6⟩
  | 3,4,3,1,_,_ => ⟨-2,0⟩
  | 3,4,3,2,_,_ => ⟨2,4⟩
  | 3,4,3,4,2,2 => ⟨0,0⟩
  | 3,4,3,4,3,2 => ⟨2,3⟩
  | 3,4,3,4,3,3 => ⟨0,0⟩
  | 3,4,4,2,_,_ => ⟨2,3⟩
  | 3,4,4,3,2,0 => ⟨1,3⟩
  | 3,4,4,3,2,1 => ⟨-1,3⟩
  | 3,4,4,3,3,0 => ⟨1,0⟩
  | 3,4,4,3,3,1 => ⟨1,0⟩
  | 3,4,4,4,_,_ => ⟨2,4⟩
  | 4,1,2,3,_,_ => ⟨-2,0⟩
  | 4,1,3,3,_,_ => ⟨-2,0⟩
  | 4,1,4,0,_,_ => ⟨-2,0⟩
  | 4,1,4,1,_,_ => ⟨-2,0⟩
  | 4,2,1,3,_,_ => ⟨-2,0⟩
  | 4,2,2,2,_,_ => ⟨2,6⟩
  | 4,2,2,3,_,_ => ⟨2,5⟩
  | 4,2,2,4,3,0 => ⟨1,6⟩
  | 4,2,2,4,3,1 => ⟨-1,6⟩
  | 4,2,2,4,4,0 => ⟨1,0⟩
  | 4,2,2,4,4,1 => ⟨1,0⟩
  | 4,2,3,0,_,_ => ⟨2,5⟩
  | 4,2,3,1,_,_ => ⟨-2,5⟩
  | 4,2,3,2,_,_ => ⟨2,5⟩
  | 4,2,3,3,_,_ => ⟨2,2⟩
  | 4,2,3,4,_,_ => ⟨2,5⟩
  | 4,2,4,1,_,_ => ⟨-2,0⟩
  | 4,2,4,2,3,3 => ⟨0,0⟩
  | 4,2,4,2,3,4 => ⟨2,3⟩
  | 4,2,4,2,4,3 => ⟨2,2⟩
  | 4,2,4,2,4,4 => ⟨0,0⟩
  | 4,2,4,3,_,_ => ⟨2,2⟩
  | 4,3,1,_,_,_ => ⟨-2,0⟩
  | 4,3,2,0,_,_ => ⟨2,6⟩
  | 4,3,2,1,_,_ => ⟨-2,6⟩
  | 4,3,2,2,_,_ => ⟨2,6⟩
  | 4,3,2,3,_,_ => ⟨2,1⟩
  | 4,3,2,4,_,_ => ⟨2,1⟩
  | 4,3,3,4,2,0 => ⟨1,0⟩
  | 4,3,3,4,2,1 => ⟨-1,0⟩
  | 4,3,3,4,3,0 => ⟨1,0⟩
  | 4,3,3,4,3,1 => ⟨1,0⟩
  | 4,3,4,3,2,2 => ⟨0,0⟩
  | 4,3,4,3,2,3 => ⟨2,3⟩
  | 4,3,4,3,3,2 => ⟨2,2⟩
  | 4,3,4,3,3,3 => ⟨0,0⟩
  | 4,3,4,4,_,_ => ⟨2,2⟩
  | 4,4,2,2,0,3 => ⟨2,2⟩
  | 4,4,2,2,1,3 => ⟨-2,2⟩
  | 4,4,2,3,_,_ => ⟨2,2⟩
  | 4,4,3,3,0,2 => ⟨2,2⟩
  | 4,4,3,3,1,2 => ⟨2,2⟩
  | 4,4,3,3,1,3 => ⟨-2,0⟩
  | 4,4,3,4,_,_ => ⟨2,2⟩
  | 4,4,4,4,0,0 => ⟨1,0⟩
  | 4,4,4,4,0,1 => ⟨1,0⟩
  | 4,4,4,4,1,0 => ⟨-1,0⟩
  | 4,4,4,4,1,1 => ⟨-1,0⟩
  | 4,4,4,4,2,0 => ⟨1,0⟩
  | 4,4,4,4,2,1 => ⟨-1,0⟩
  | 4,4,4,4,2,2 => ⟨0,0⟩
  | _,_,_,_,_,_ => ⟨2,0⟩

/-- Twice the matrix with zero extension to inadmissible channels. -/
def numerator (a b c t x y : Label) : Term :=
  Dihedral.Symbols.extend N onPath a b c t x y

/-- Transpose and correct for the intermediate dimensions. -/
def invNumerator (a b c t y x : Label) : Term :=
  Dihedral.Symbols.transpose numerator a b c t y x

noncomputable def symbol (z : ℂ) : Table := Dihedral.Symbols.evaluate numerator z

noncomputable def inverse (z : ℂ) : Table := Dihedral.Symbols.evaluate invNumerator z

theorem supported (z : ℂ) : Supported N (symbol z) :=
  Dihedral.Symbols.supported N onPath z

theorem normalized (z : ℂ) : Normalized N 0 (symbol z) :=
  Dihedral.Symbols.normalized (A := numerator) (by decide +kernel) z

theorem phase_symbol (z : ℂ) : phase (symbol z) = z := by
  change RootTerm.eval z (⟨2,1⟩ : Term) / 2 * (RootTerm.eval z (⟨2,0⟩ : Term) / 2) /
    (RootTerm.eval z (⟨2,0⟩ : Term) / 2) = _
  norm_num

theorem phase_rotation (z : ℂ) : phase (fun a b c t x y =>
    symbol z (rotation a) (rotation b) (rotation c) (rotation t)
      (rotation x) (rotation y)) = z ^ 4 := by
  change RootTerm.eval z (⟨2,4⟩ : Term) / 2 * (RootTerm.eval z (⟨2,0⟩ : Term) / 2) /
    (RootTerm.eval z (⟨2,0⟩ : Term) / 2) = _
  norm_num

theorem phase_counter (z : ℂ) : phase (fun a b c t x y =>
    symbol z (rotation.symm a) (rotation.symm b) (rotation.symm c) (rotation.symm t)
      (rotation.symm x) (rotation.symm y)) = z ^ 2 := by
  change RootTerm.eval z (⟨2,2⟩ : Term) / 2 * (RootTerm.eval z (⟨2,0⟩ : Term) / 2) /
    (RootTerm.eval z (⟨2,0⟩ : Term) / 2) = _
  norm_num

end CatLib.RepD14.Symbols
