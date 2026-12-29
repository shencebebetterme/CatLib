/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:06:06 +08:00
-/
module

public import CatLib.Models.IzumiXu.Channels

/-! # The sign of the square root in Izumi–Xu coefficients

Changing the sign of √(3t) sends a to −a on the invertible lines and
reverses the character index in each block of three slots. Additionally
the vertices X ⊗ X → a for invertible a change sign. The kernel checks
the resulting identity on occupied channels only.
-/

@[expose] public section
namespace CatLib.IzumiXu.Galois
open Coeff
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def flip (x : R) : R := ((x.1.1,-x.1.2),(x.2.1,-x.2.2))

def reverse (i : ℕ) : ℕ := (3-i%3)%3 + 3*(i/3)

def negative (a b x : Label) : Bool := a = 3 && b = 3 && x != 3

def changeSign (v : Bool) (z : R) : R := if v then -z else z

def Changes (s : Branch) : Prop :=
  ∀ (a b c d x y : Label) (i : Fin (rule s a b x)) (j : Fin (rule s x c d))
    (l : Fin (rule s b c y)) (m : Fin (rule s a y d)),
    changeSign (negative b c y != negative a y d)
      (numerator s (dual a) (dual b) (dual c) (dual d) (dual x)
        (reverse i) (reverse j) (dual y) (reverse l) (reverse m)) =
    changeSign (negative a b x != negative x c d)
      (flip (numerator s a b c d x i j y l m))

theorem changes : ∀ s, Changes s := by
  intro s
  cases s <;> unfold Changes <;> decide +kernel

end CatLib.IzumiXu.Galois
