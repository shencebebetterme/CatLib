/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:38:41 +08:00
-/
module

public import CatLib.Models.RankFour.Catalog
public import CatLib.Models.TwoDTwo.Coefficients

/-! # Real recoupling coefficients for the 2D2 even part

The formulas use Izumi, *The classification of 3ⁿ subfactors and related
fusion categories*, arXiv:1609.07604, §§3, 4, 8 and 9. We take his real
accompanying solution for ℤ/4 and pass to the quotient by the element 2.
The labels are 1, α, ρ, αρ. For each noninvertible output of a product of
two noninvertibles the two lifts through ℤ/4 give the two slots.

Concretely write a vertex as W λʳ, for W equal to 1, S or Tᵢ, with
λ² = 1, λ Tᵢ = (-1)ⁱ Tᵢ λ and α(λ) = -λ. For a left path, concatenate
the two words. For a right path, first apply the endomorphism attached to
the first input to its initial vertex. Taking the matching coefficient
gives the real matrix element. The subsequent proofs check these finite
formulas directly, without assuming existence of a subfactor.
-/

@[expose] public section
namespace CatLib.TwoDTwo
open Coeff

abbrev Label := Fin 4

abbrev multiplicity := RankFour.Model.evenPart2D2.table

/-- The signs of the ℤ/4 action on the four isometries Tᵢ. -/
def negative (h i : ℕ) : Bool :=
  match h % 4, i % 4 with
  | 1, 3 | 3, 1 | 2, 1 | 2, 3 => true
  | _, _ => false

def signed (s : Bool) (x : R) : R := if s then -x else x

/-- Twice the entries of the first row of each Izumi matrix. -/
def first : ℕ → R
  | 0 => ((1, -2), 0)
  | 1 => ((0, -1), (1, 0))
  | 2 => ((1, 0), 0)
  | _ => ((0, -1), (-1, 0))

/-- Twice the (p,q) entry of the matrix indexed by i. -/
def matrix (i p q : ℕ) : R :=
  if p = 0 ∨ q = 0 then first (p + q)
  else if p = q then
    let s := match p, i with
      | 1, 3 | 2, 1 | 2, 3 | 3, 1 => true
      | _, _ => false
    signed s (first (4 - p))
  else
    let s := match p + q, i with
      | 3, 2 | 3, 3 | 4, 0 | 5, 1 | 5, 2 => true
      | _, _ => false
    signed s ((-1, 0), 0)

/-- The first coordinate encodes T₀,...,T₃,S,1 by 0,...,5.
The second coordinate gives the exponent of λ. -/
def vertex (a b d : Label) (i : ℕ) : ℕ × ℕ :=
  let s := (a.val % 2 + (if a.val < 2 then b.val % 2 else 4 - b.val % 2)) % 4
  if a.val < 2 ∨ b.val < 2 then (5, s / 2)
  else if d.val < 2 then (4, s / 2)
  else ((d.val - 2 + s + 2 * i) % 4, i)

def weight (w : ℕ) : ℕ := if w < 4 then w else 0

def shiftWord (a w : ℕ) : ℕ := if w < 4 then (w + 2 * a) % 4 else w

/-- Coefficient of TₕTₕ in ρ(S), multiplied by two. -/
def mixed : R := (0, (0, 2))

/-- The S coefficient of ρ(S), multiplied by two. -/
def cup : R := ((-2, 4), 0)

/-- Compare the two words after taking out the λ powers. The last branch
expands αᵍρ(Tᵢ) by applying αᵍ⁻ⁱ to Izumi's formula for αⁱρ(Tᵢ). -/
def compareWords (a : Label) (l m i j : ℕ) : R :=
  let g := a.val % 2
  if i = 5 ∨ a.val < 2 then
    let u := if l = 5 then m else l
    let v := if i = 5 then j else shiftWord g i
    if u = v then signed (negative g (weight i)) scale else 0
  else if i = 4 then
    if l = 4 then cup else if l = m then mixed else 0
  else
    let b := (2 * g + 4 - i) % 4
    let r := g + 4 - i
    if j = 4 then
      if l = b ∧ m = 4 then signed (negative r i) scale else 0
    else
      let q := (j + 4 - b) % 4
      if l = 4 then
        if q = 0 then signed (negative r i) mixed else 0
      else if m = (l + q) % 4 then
        let p := (l + 4 - b) % 4
        signed (negative r (i + p) ^^ negative r (i + p + q) ^^ negative r (i + q))
          (matrix i p q)
      else 0

/-- The common denominator is two. Only values on admissible paths matter. -/
def numerator (a b c d x : Label) (i j : ℕ) (y : Label) (h k : ℕ) : R :=
  let l := vertex a b x i
  let m := vertex x c d j
  let u := vertex b c y h
  let v := vertex a y d k
  if (l.2 + m.2) % 2 = (u.2 + v.2) % 2 then
    signed (decide ((l.2 * weight m.1 + u.2 * (a.val + weight v.1)) % 2 = 1))
      (compareWords a l.1 m.1 u.1 v.1)
  else 0

end CatLib.TwoDTwo
