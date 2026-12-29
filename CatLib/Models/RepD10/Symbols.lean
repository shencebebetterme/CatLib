/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:11:50 +08:00
-/
module

public import CatLib.Models.RepD10.Gauge
public import CatLib.Models.Dihedral.Symbols

/-! # Recoupling matrices of the dihedral rule

In the twelve-pivot gauge every coefficient is half an integer times a
power of a fifth root. A trivalent channel with doublet intermediate
object contributes a factor of two when passing to the inverse matrix.
-/

@[expose] public section
namespace CatLib.RepD10.Symbols
open FSymbol

abbrev Term := RootTerm 5

/-- Twice the entry on an admissible path. The boundary with a unit
has value two, as do the twelve pivots. -/
def onPath (a b c t x y : Fin 4) : Term :=
  match a.val, b.val, c.val, t.val, x.val, y.val with
  | 1,2,2,0,_,_ => ⟨-2,3⟩
  | 1,2,2,1,_,_ => ⟨-2,2⟩
  | 1,2,3,_,_,_ => ⟨-2,0⟩
  | 1,3,2,3,_,_ => ⟨-2,0⟩
  | 1,3,3,2,_,_ => ⟨-2,0⟩
  | 2,1,2,3,_,_ => ⟨-2,0⟩
  | 2,1,3,3,_,_ => ⟨-2,0⟩
  | 2,2,1,0,_,_ => ⟨-2,2⟩
  | 2,2,1,1,_,_ => ⟨-2,3⟩
  | 2,2,2,2,0,0 => ⟨1,0⟩
  | 2,2,2,2,0,1 => ⟨-1,3⟩
  | 2,2,2,2,1,0 => ⟨-1,2⟩
  | 2,2,2,2,1,1 => ⟨1,0⟩
  | 2,2,2,2,1,3 => ⟨2,2⟩
  | 2,2,2,2,3,0 => ⟨-1,0⟩
  | 2,2,2,2,3,1 => ⟨-1,3⟩
  | 2,2,2,2,3,3 => ⟨0,0⟩
  | 2,2,3,1,_,_ => ⟨-2,3⟩
  | 2,2,3,3,0,3 => ⟨-2,2⟩
  | 2,2,3,3,1,2 => ⟨-2,2⟩
  | 2,2,3,3,1,3 => ⟨-2,4⟩
  | 2,3,1,3,_,_ => ⟨-2,0⟩
  | 2,3,2,0,_,_ => ⟨-2,0⟩
  | 2,3,2,2,_,_ => ⟨-2,3⟩
  | 2,3,2,3,2,2 => ⟨0,0⟩
  | 2,3,2,3,2,3 => ⟨-2,2⟩
  | 2,3,2,3,3,3 => ⟨0,0⟩
  | 2,3,3,0,_,_ => ⟨2,1⟩
  | 2,3,3,1,_,_ => ⟨2,4⟩
  | 2,3,3,2,2,0 => ⟨1,0⟩
  | 2,3,3,2,2,1 => ⟨1,0⟩
  | 2,3,3,2,3,0 => ⟨-1,2⟩
  | 2,3,3,2,3,1 => ⟨1,2⟩
  | 3,1,2,3,_,_ => ⟨-2,0⟩
  | 3,1,3,2,_,_ => ⟨-2,0⟩
  | 3,2,1,_,_,_ => ⟨-2,0⟩
  | 3,2,2,0,_,_ => ⟨-2,0⟩
  | 3,2,2,1,_,_ => ⟨2,2⟩
  | 3,2,2,2,_,_ => ⟨-2,3⟩
  | 3,2,2,3,2,0 => ⟨-1,0⟩
  | 3,2,2,3,2,1 => ⟨1,3⟩
  | 3,2,2,3,3,0 => ⟨-1,0⟩
  | 3,2,2,3,3,1 => ⟨-1,3⟩
  | 3,2,3,0,_,_ => ⟨2,1⟩
  | 3,2,3,1,_,_ => ⟨-2,1⟩
  | 3,2,3,2,2,2 => ⟨0,0⟩
  | 3,2,3,2,2,3 => ⟨2,2⟩
  | 3,2,3,2,3,2 => ⟨2,2⟩
  | 3,2,3,2,3,3 => ⟨0,0⟩
  | 3,2,3,3,_,_ => ⟨-2,0⟩
  | 3,3,1,2,_,_ => ⟨-2,0⟩
  | 3,3,2,0,_,_ => ⟨2,3⟩
  | 3,3,2,2,0,3 => ⟨-2,2⟩
  | 3,3,2,2,1,3 => ⟨2,2⟩
  | 3,3,2,3,_,_ => ⟨-2,2⟩
  | 3,3,3,2,_,_ => ⟨-2,1⟩
  | 3,3,3,3,0,0 => ⟨1,0⟩
  | 3,3,3,3,0,1 => ⟨1,0⟩
  | 3,3,3,3,0,2 => ⟨-2,2⟩
  | 3,3,3,3,1,0 => ⟨1,0⟩
  | 3,3,3,3,1,1 => ⟨1,0⟩
  | 3,3,3,3,1,2 => ⟨2,2⟩
  | 3,3,3,3,2,0 => ⟨-1,2⟩
  | 3,3,3,3,2,1 => ⟨1,2⟩
  | 3,3,3,3,2,2 => ⟨0,0⟩
  | _,_,_,_,_,_ => ⟨2,0⟩

/-- Twice the matrix with zero extension to inadmissible channels. -/
def numerator (a b c t x y : Fin 4) : Term :=
  Dihedral.Symbols.extend N onPath a b c t x y

/-- Transpose and correct for the intermediate dimensions. -/
def invNumerator (a b c t y x : Fin 4) : Term :=
  Dihedral.Symbols.transpose numerator a b c t y x

noncomputable def symbol (z : ℂ) : Table := Dihedral.Symbols.evaluate numerator z

noncomputable def inverse (z : ℂ) : Table := Dihedral.Symbols.evaluate invNumerator z

theorem supported (z : ℂ) : Supported N (symbol z) :=
  Dihedral.Symbols.supported N onPath z

theorem normalized (z : ℂ) : Normalized N 0 (symbol z) :=
  Dihedral.Symbols.normalized (A := numerator) (by decide +kernel) z

theorem phase_symbol (z : ℂ) : phase (symbol z) = z := by
  change -(RootTerm.eval z (⟨-2,1⟩ : Term) / 2 / (RootTerm.eval z (⟨2,0⟩ : Term) / 2)) = z
  norm_num [div_eq_mul_inv, mul_inv_rev]
  ring

theorem phase_swap (z : ℂ) : phase (fun a b c t x y =>
    symbol z (swap a) (swap b) (swap c) (swap t) (swap x) (swap y)) = z⁻¹ := by
  change -(RootTerm.eval z (⟨2,0⟩ : Term) / 2 / (RootTerm.eval z (⟨-2,1⟩ : Term) / 2)) = z⁻¹
  norm_num [div_eq_mul_inv, mul_inv_rev]
  ring

end CatLib.RepD10.Symbols
