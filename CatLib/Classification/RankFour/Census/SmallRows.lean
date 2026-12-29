/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:05:26 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Elimination
public import CatLib.Classification.RankFour.Census.Perron

/-! # Testing the short list of first fusion matrices

We bound five mixed coefficients by the Casimir diagonal before choosing
the remaining diagonal and solving the associativity equations.

Adapted from the CatLib formalization of Dong–Palcoux–Plessis,
*Grothendieck rings of complex fusion categories: rank 4*, §§10–11.
-/

@[expose] public section
namespace CatLib.RankFour.Census
set_option maxHeartbeats 720000

def covered (p : Parameters) : Bool :=
  !(admissibleSquares p && decide p.equations && p.traceTest && perronTest p) ||
    (relabelings p).any fun q => decide (q ∈ shortCandidates)

def firstDiagonal (b c d e f : ℕ) : Bool :=
  let used := 2*b^2 + 2*c^2 + d^2 + 2*e^2 + f^2
  if 175 < used then true else
    let dom := if b = 0 ∧ c = 0 then [1] else List.range (13-b-c)
    dom.all fun a => decide (175 < a^2+used) || (completions a b c d e f).all covered

def firstRow (b c d : ℕ) : Bool :=
  (List.range 10).all fun e =>
    decide (175 < 2*b^2 + 2*c^2 + d^2 + 2*e^2) ||
      (List.range 13).all fun f => firstDiagonal b c d e f

def pair (b c : ℕ) : Bool := (List.range 13).all fun d => firstRow b c d

def slice (b : ℕ) : Bool := (List.range (13-b)).all fun c =>
  decide (c < b ∨ 175 < 2*b^2 + 2*c^2) || pair b c

def complete : Bool := (List.range 7).all slice

end CatLib.RankFour.Census
