/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:25:03 +08:00
-/
module

public import CatLib.FusionCategory.Fibonacci.Hexagon

/-! # The two multiplicity-three recouplings of the adjoint E₈ generators -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

/-- The ordered words are the unit, A, Y and AY. Here A is the central
Fibonacci generator. The overlap YYY has one channel to the unit, one
to A and three each to Y and AY. Its Y channels are ordered by the
intermediate labels 1, Y, AY. Its AY channels are ordered by Y, AY
through AYY → AY, and AY through AYY → AAY → AY. -/
@[ext] structure Coefficients where
  a : ℂ
  z : ℂ
  e : ℂ
  h : ℂ
  b00 : ℂ
  b01 : ℂ
  b02 : ℂ
  b10 : ℂ
  b11 : ℂ
  b12 : ℂ
  b20 : ℂ
  b21 : ℂ
  b22 : ℂ
  c00 : ℂ
  c01 : ℂ
  c02 : ℂ
  c10 : ℂ
  c11 : ℂ
  c12 : ℂ
  c20 : ℂ
  c21 : ℂ
  c22 : ℂ

namespace Coefficients
variable (M : Coefficients)

/-- Matrix of the three Y channels. Rows correspond to right-first
decompositions and columns to left-first decompositions. -/
def Y : Matrix (Fin 3) (Fin 3) ℂ :=
  !![M.b00, M.b01, M.b02; M.b10, M.b11, M.b12; M.b20, M.b21, M.b22]

/-- Matrix of the three AY channels with the same convention. -/
def AY : Matrix (Fin 3) (Fin 3) ℂ :=
  !![M.c00, M.c01, M.c02; M.c10, M.c11, M.c12; M.c20, M.c21, M.c22]

/-- Fix the two off-diagonal entries next to the unit by rescaling
the two non-vacuum inclusions into YY. -/
def Normal : Prop := M.b01 = 1 ∧ M.b02 = 1

/-- The signs of the two trivalent inclusions affect only four entries.
Comparing these entries will remove the residual sign ambiguity. -/
def negated : Coefficients :=
  { M with c02 := -M.c02, c12 := -M.c12, c20 := -M.c20, c21 := -M.c21 }

local notation "a" => M.a
local notation "z" => M.z
local notation "e" => M.e
local notation "h" => M.h
local notation "b00" => M.b00
local notation "b01" => M.b01
local notation "b02" => M.b02
local notation "b10" => M.b10
local notation "b11" => M.b11
local notation "b12" => M.b12
local notation "b20" => M.b20
local notation "b21" => M.b21
local notation "b22" => M.b22
local notation "c00" => M.c00
local notation "c01" => M.c01
local notation "c02" => M.c02
local notation "c10" => M.c10
local notation "c11" => M.c11
local notation "c12" => M.c12
local notation "c20" => M.c20
local notation "c21" => M.c21
local notation "c22" => M.c22

/-- The equations used below are coordinates of fourfold recoupling.
The indices match the channel numbering above. They are consequences
of the pentagon, with no invertibility conditions on individual entries. -/
structure Equations : Prop where
  cup : b00 = b01*b10*e
  left : b01*b12 = b02*c00*e
  right : b02*(c00-c01*e) = 0
  extra : b10*b21 = b20*c00*e
  turn : b01*b11*(e-1) = 0
  centre : b10*(c01*h-c11) = 0
  side : b20*(c00-c10*e) = 0
  top : b00*b02+b01*b12*e+b02*b22*h = 0
  middle : b00*b01+b01*b11*e+b02*b21*h = 0
  bottom : b01*b20+b11*b21*e+b21*b22*h = 0
  off : c01*c10*h+c11^2*e+c12*c21*h = 0
  corner : c00^2*h+c01*c10*e+c02*c20*h = 0
  edge : c02*c10*h+c11*c12*e+c12*c22*h = 0
  loop : b00^2+b01*b10*e+b02*b20*h = 1
  diag : c00*c10*h+c10*c11*e+c12*c20*h = e*h
  swap : c00*c01*h+c01*c11*e+c02*c21*h = e*h
  mixed : a*b12*b20*c01+b10*c00*c10+b20*c02*c12 = 0
  twisted : b02*b20+b12*b21*e+b22^2*h = h^2*z^2
  square : b11*c01*c10+c00^2*c11-c01*c10+c02*c11*c20 = 0
  phase : b12*b21*c10+b22*c01*c11+b22*c12*c21 = c01*c11*z^2+c02*c21*z

end Coefficients

end CatLib.RankFour.AdjointE8
