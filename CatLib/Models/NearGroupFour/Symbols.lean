/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:38:52 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.IntegerSymbols

/-! # Recoupling tables for the two near-group rows of order four

There are four invertible labels, followed by X. Each character of the
group indexes a copy of X in X². The phases below are in eighths of a turn.
The kernel checks of the recoupling laws use the resulting integer tables.

The formulas use Evans–Gannon, *Near-group fusion categories and their
doubles*, arXiv:1208.1500, (2.4)–(2.6) and Corollary 5, with the
parameters of Izumi, *A Cuntz algebra approach to the classification of
near-group categories*, arXiv:1512.04288, Examples 9.5 and 9.6. We take
the coefficient from the left tree to the right tree. In particular
the scalar on the four-X channel uses the conjugate of b.
-/

@[expose] public section
namespace CatLib.NearGroupFour

abbrev Label := Fin 5

inductive Shape where
  | klein
  | cyclic
deriving DecidableEq

namespace Shape

/-- Addition on the four character labels. -/
def plus : Shape → ℕ → ℕ → ℕ
  | .klein, i, j => (i+j)%2 + 2*((i/2+j/2)%2)
  | .cyclic, i, j => (i+j)%4

def minus : Shape → ℕ → ℕ → ℕ
  | .klein, i, j => plus .klein i j
  | .cyclic, i, j => (i+4-j)%4

/-- Exponent of the symmetric bicharacter. -/
def pair : Shape → ℕ → ℕ → ℕ
  | .klein, i, j => 4*((i*j+i/2*(j/2))%2)
  | .cyclic, i, j => 2*((i*j)%4)

/-- Quadratic refinement with polarization the inverse bicharacter. -/
def quad : Shape → ℕ → ℕ
  | .klein, i => if i = 1 then 2 else if i = 2 then 6 else 0
  | .cyclic, i => if i = 0 then 0 else if i = 2 then 4 else 7

def phase : Shape → ℕ
  | .klein => 0
  | .cyclic => 3

end Shape

def rule (s : Shape) (a b t : Label) : ℕ :=
  if a.val < 4 then
    if b.val < 4 then if t.val = s.plus a.val b.val then 1 else 0
    else if t = 4 then 1 else 0
  else if b.val < 4 then if t = 4 then 1 else 0
  else if t = 4 then 4 else 1

/-- Operations on the scaled integral coordinates. Writing d for the
dimension of X, the five constants stand for 1, 1/d, 1/2, 1/√d, 1/(2√d),
all with the same denominator. -/
structure Arithmetic (R : Type) where
  scale : R
  invDim : R
  half : R
  u : R
  halfU : R
  scalar : ℕ → R
  rot : ℕ → R → R
  conj : R → R
  times : R → R → R

namespace Arithmetic
variable {R : Type} [Zero R] (A : Arithmetic R) (s : Shape)

/-- The coefficient indexed by (x,i,j) on the left tree and (y,k,l)
on the right, before division by the common denominator. -/
def numerator (a b c d x : Label) (i j : ℕ) (y : Label) (k l : ℕ) : R :=
  if a.val < 4 then
    if b.val < 4 then A.scale
    else if c.val < 4 then A.rot (s.pair a.val c.val) A.scale
    else if d.val < 4 then A.scale
    else if j = k then A.rot (8 - s.pair a.val k) A.scale else 0
  else if b.val < 4 then
    if c.val < 4 then A.scale
    else if d.val < 4 then A.rot (s.pair b.val d.val) A.scale
    else if j = s.plus l b.val then A.scale else 0
  else if c.val < 4 then
    if d.val < 4 then A.scale
    else if i = s.plus l c.val then A.rot (8 + s.pair c.val l - s.quad c.val) A.scale else 0
  else if d.val < 4 then A.rot (8 + s.quad k + s.phase - s.pair i (s.plus d.val k)) A.half
  else if x.val < 4 then
    if y.val < 4 then A.rot (8 - s.pair x.val y.val) A.invDim
    else A.rot (8 + s.pair l (s.minus x.val k) - s.phase) A.halfU
  else if y.val < 4 then
    if s.plus (s.plus i j) y.val = 0 then A.rot (8 - s.quad (s.plus i y.val)) A.u else 0
  else if l = s.plus i j then
    A.rot (16 - s.quad j - s.pair k l) (A.scalar (s.minus k j))
  else 0

def symbols : FusionMultiplicity.IntegerSymbols 5 R :=
  ⟨rule s,A.scale,A.times,A.numerator s,fun a b c d x i j y k l =>
    A.conj (A.numerator s a b c d x i j y k l)⟩

end Arithmetic
end CatLib.NearGroupFour
