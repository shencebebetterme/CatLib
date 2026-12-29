/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:49:43 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.PentagonTransport
public import CatLib.Models.TwoDTwo.Inverses
public import Mathlib.Tactic.FinCases

/-! # Translation by the nontrivial invertible line in 2D2

Marking a vertex of a polygon tensors every incident edge with α. The
triangle bases then change by signed permutations. The signs are read
from the associators with one invertible input. At the middle vertex
there is a correction `(-1)^a` coming from the choice α² ≅ 1.
-/

@[expose] public section
namespace CatLib.TwoDTwo
open Coeff FusionMultiplicity

private theorem times_neg (x y : R) :
    times (-x) y = -times x y ∧ times x (-y) = -times x y := by
  by_cases h : x = 0 ∨ y = 0
  · rcases h with rfl | rfl <;> simp [times]
  obtain ⟨hx, hy⟩ := not_or.mp h
  simp [times, hx, hy, shift, mul, Prod.ext_iff]
  ring_nf
  simp

/-- Multiplication by the two real phases ±1. -/
def signs : symbols.PhaseAction (Fin 2) where
  act p := signed (p == 1)
  id _ := rfl
  zero p := by unfold signed; split <;> simp
  add p x y := by unfold signed; split <;> simp [add_comm]
  times p q x y := by
    fin_cases p <;> fin_cases q
    · rfl
    · exact (times_neg x y).2
    · exact (times_neg x y).1
    · change times (-x) (-y) = times x y
      rw [(times_neg x (-y)).1, (times_neg x y).2, neg_neg]

namespace Translation

/-- Tensor a label with α. -/
def flip : Label ≃ Label where
  toFun := ![1, 0, 3, 2]
  invFun := ![1, 0, 3, 2]
  left_inv := by unfold Function.LeftInverse; decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse; decide +kernel

def edge (u v : Bool) : Label ≃ Label := if u = v then Equiv.refl _ else flip

theorem preserves : ∀ (u v w : Bool) (a b c : Label), multiplicity a b c =
    multiplicity (edge u v a) (edge v w b) (edge u w c) := by decide +kernel

/-- On the two-dimensional trivalent spaces, the parity of the two
edges at the marked vertex determines whether the slots are swapped. -/
def swaps (u v w : Bool) (a b c : Label) : Bool :=
  if u then (a.val + c.val) % 2 == 1
  else if v then (a.val + b.val) % 2 == 1
  else if w then (b.val + c.val) % 2 == 1
  else false

def slot (u v w : Bool) (a b c : Label) :
    Fin (multiplicity a b c) ≃ Fin (multiplicity (edge u v a) (edge v w b) (edge u w c)) :=
  (if swaps u v w a b c then Fin.revPerm else Equiv.refl _).trans
    (finCongr (preserves u v w a b c))

def phase (u v w : Bool) (a b c : Label) (i : ℕ) : Bool :=
  let j := if swaps u v w a b c then multiplicity a b c - 1 - i else i
  if u then numerator 1 a b (flip c) (flip a) 0 j c i 0 == -scale
  else if v then ((a.val % 2 == 1) ^^
    (numerator (flip a) 1 b c a 0 i (flip b) 0 j == -scale))
  else if w then numerator a b 1 (flip c) c i 0 (flip b) 0 j == -scale
  else false

def action : symbols.Relabeling Bool (Fin 2) :=
  ⟨edge, slot, fun u v w a b c i => if phase u v w a b c i then 1 else 0⟩

theorem identity : action.Face signs false false false false := by
  unfold IntegerSymbols.Relabeling.Face
  intros
  rfl

set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

theorem first (u : Bool) : action.Face signs u false false false := by
  cases u
  · exact identity
  unfold IntegerSymbols.Relabeling.Face
  decide +kernel

theorem second (u : Bool) : action.Face signs false u false false := by
  cases u
  · exact identity
  unfold IntegerSymbols.Relabeling.Face
  decide +kernel

theorem third (u : Bool) : action.Face signs false false u false := by
  cases u
  · exact identity
  unfold IntegerSymbols.Relabeling.Face
  decide +kernel

theorem last (u : Bool) : action.Face signs false false false u := by
  cases u
  · exact identity
  unfold IntegerSymbols.Relabeling.Face
  decide +kernel

end Translation
end CatLib.TwoDTwo
