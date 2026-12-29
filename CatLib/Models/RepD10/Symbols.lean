/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:11:50 +08:00
-/
module

public import CatLib.Models.RepD10.Gauge
public import CatLib.FusionCategory.FSymbol.RootTerm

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
  if N a b x ∧ N x c t ∧ N b c y ∧ N a y t then onPath a b c t x y else ⟨0,0⟩

/-- Transpose, invert the root, and account for the ratio of dimensions
of the two intermediate channels in a nontrivial block. -/
def invNumerator (a b c t y x : Fin 4) : Term :=
  let w := (numerator a b c t x y).bar
  if a.val ≥ 2 ∧ b.val ≥ 2 ∧ c.val ≥ 2 ∧ t.val ≥ 2 then
    if x.val < 2 ∧ y.val ≥ 2 then ⟨w.n / 2,w.p⟩
    else if x.val ≥ 2 ∧ y.val < 2 then ⟨w.n * 2,w.p⟩ else w
  else w

noncomputable def symbol (z : ℂ) : Table :=
  fun a b c t x y => RootTerm.eval z (numerator a b c t x y) / 2

noncomputable def inverse (z : ℂ) : Table :=
  fun a b c t y x => RootTerm.eval z (invNumerator a b c t y x) / 2

theorem supported (z : ℂ) : Supported N (symbol z) := by
  intro a b c t x y h
  by_contra hn
  simp [symbol, numerator, hn] at h

theorem normalized (z : ℂ) : Normalized N 0 (symbol z) := by
  have h : ∀ a c t, N a c t → numerator a 0 c t a c = ⟨2,0⟩ := by decide +kernel
  intro a c t ht
  norm_num [symbol, h a c t ht]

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
