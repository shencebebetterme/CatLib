/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:25:39 +08:00
-/
module

public import CatLib.Classification.RankFive.QuarticTrace.Residues

/-!
# Exact integer tests for cyclic descent

The first test uses the integral second translate to enforce the
parity in (6.5). The second uses (6.6) directly. The norm and the two
alternating products are then tested using only integer squares.
Compare S. Palcoux, *Grothendieck rings of complex fusion categories:
rank 5*, hexagon:2611.00986v3, §6.3, p. 13.
-/

@[expose] public section
namespace CatLib.RankFive.CyclicQuartic
open QuarticTrace
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

/-- Numerator of the pair bound at denominator 1000. -/
def cap (g : ℕ) : ℕ := if g = 4 then 654 else 708

/-- Both Fourier tests, with `u` equal to the square of the magnitude. -/
def pairTest (g A L u : ℕ) : Bool :=
  decide (1000000*L^2 < cap g ^ 2 * u) ||
  (List.range (L/2+1)).any fun s =>
    let z := L-2*s
    decide (4*s < A ∧ u < (A-4*s)^2 ∧ 1000000*z^2 ≤ cap g ^ 2 * u ∧
      (3*z^2 ≤ u ∨ (2*u).sqrt^2 = 2*u))

/-- A difference of two nonnegative terms must be strictly positive
and become a perfect square after multiplication by `u`. -/
def reject (u left right : ℕ) : Bool :=
  let X := u*(left-right)
  decide (left ≤ right ∨ X.sqrt^2 ≠ X)

/-- Resolve the two possible signs of the first alternating product. -/
def rejectProducts (A u C H : ℕ) : Bool :=
  let y := C^2-4*H
  let t := A^2+u-8*C
  let v := 4*A^2*u+64*y
  let z := (u*y).sqrt
  decide (z^2 ≠ u*y) ||
    (reject u (t^2+32*A*z) v && reject u (t^2) (v+32*A*z))

def productsTest (g r A u : ℕ) : Bool :=
  (progression g ((A^2+u)/8) (2*r^2)).all fun C =>
    if 8*C < A^2+u then
      (progression g (min ((A^2-u)^2/256) (C^2/4)) (r^4)).all fun H =>
        if 0 < H ∧ 4*H ≤ C^2 then rejectProducts A u C H else true
    else true

def check (g r k : ℕ) : Bool :=
  let A := 4*r+g*k
  let L := 4*(r-1)+(g-1)*k
  if 4 < A ∧ A < 72 ∧ 1000*L < cap g * A then
    (residues g r A).all fun u =>
      if pairTest g A L u then productsTest g r A u else true
  else true

theorem computed :
    ((List.range 68).all fun i =>
      let f := i+4
      (List.range (71/f)).all fun j =>
        let r := j+1
        (List.range (71/(f*r)+1)).all fun k => check (f*r) r k) = true := by
  decide +kernel

end CatLib.RankFive.CyclicQuartic
