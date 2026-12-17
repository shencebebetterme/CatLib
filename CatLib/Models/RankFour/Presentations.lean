/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import Mathlib.Data.Fin.VecNotation

/-! # Two presentations for rank-four multiplication tables

These are the matrices in the section “Completeness of the bounded census” of
hexagon:2611.00645v1. The convention is row input, column output. Natural
parameters describe ordinary multiplicities and integer parameters allow signed lifts.
-/

@[expose] public section

namespace CatLib.RankFour

variable {R : Type*} [Zero R] [One R]

/-- The self-dual presentation in the ordered basis `1,X,Y,Z`.
The parameters are the ten symmetric nonunit triple coefficients. -/
def selfDualTable (a b c d e f g h i j : R) : Fin 4 → Fin 4 → Fin 4 → R :=
  ![![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,1,0,0], ![1,a,b,c], ![0,b,d,e], ![0,c,e,f]],
    ![![0,0,1,0], ![0,b,d,e], ![1,d,g,h], ![0,e,h,i]],
    ![![0,0,0,1], ![0,c,e,f], ![0,e,h,i], ![1,f,i,j]]]

/-- The dual-pair presentation in the ordered basis `1,X,Y,Y*`. -/
def dualPairTable (a b c d e f : R) : Fin 4 → Fin 4 → Fin 4 → R :=
  ![![![1,0,0,0], ![0,1,0,0], ![0,0,1,0], ![0,0,0,1]],
    ![![0,1,0,0], ![1,a,b,b], ![0,b,c,d], ![0,b,d,c]],
    ![![0,0,1,0], ![0,b,c,d], ![0,d,e,f], ![1,c,e,e]],
    ![![0,0,0,1], ![0,b,d,c], ![1,c,e,e], ![0,d,f,e]]]

end CatLib.RankFour
