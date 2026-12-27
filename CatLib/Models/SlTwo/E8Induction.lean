/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:04:17 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralGram
public import CatLib.Models.SlTwo.Fusion
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Integral Gram certificate for the E₈ vacuum block -/

@[expose] public section
namespace CatLib.SlTwo
open Matrix
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000

/-- Columns of the candidate restriction matrix, indexed by eight vertices. -/
def e8Induction : Matrix (Fin 29) (Fin 8) ℤ :=
  !![1,0,0,0,0,0,0,0;
     0,1,0,0,0,0,0,0;
     0,0,1,0,0,0,0,0;
     0,0,0,1,0,0,0,0;
     0,0,0,0,1,0,0,0;
     0,0,0,0,0,1,0,1;
     0,0,0,0,1,0,1,0;
     0,0,0,1,0,1,0,0;
     0,0,1,0,1,0,0,0;
     0,1,0,1,0,0,0,1;
     1,0,1,0,1,0,0,0;
     0,1,0,1,0,1,0,0;
     0,0,1,0,1,0,1,0;
     0,0,0,1,0,1,0,1;
     0,0,0,0,2,0,0,0;
     0,0,0,1,0,1,0,1;
     0,0,1,0,1,0,1,0;
     0,1,0,1,0,1,0,0;
     1,0,1,0,1,0,0,0;
     0,1,0,1,0,0,0,1;
     0,0,1,0,1,0,0,0;
     0,0,0,1,0,1,0,0;
     0,0,0,0,1,0,1,0;
     0,0,0,0,0,1,0,1;
     0,0,0,0,1,0,0,0;
     0,0,0,1,0,0,0,0;
     0,0,1,0,0,0,0,0;
     0,1,0,0,0,0,0,0;
     1,0,0,0,0,0,0,0]

/-- Representatives of the eight vertices as virtual free modules. -/
def e8Sections : Matrix (Fin 8) (Fin 29) ℤ :=
  !![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,1,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

private theorem sections_left : ∀ i j : Fin 8, (e8Sections * e8Induction) i j =
    if i=j then 1 else 0 := by decide +kernel

theorem e8Sections_left : e8Sections * e8Induction = 1 :=
  Matrix.ext fun i j => (sections_left i j).trans Matrix.one_apply.symm

theorem e8Induction_gram : ∀ i j : Fin 29, (e8Induction * e8Inductionᵀ) i j =
    (fusion 28 j 0 i : ℤ) + (fusion 28 j 10 i + (fusion 28 j 18 i + fusion 28 j 28 i)) := by
  decide +kernel

end CatLib.SlTwo
