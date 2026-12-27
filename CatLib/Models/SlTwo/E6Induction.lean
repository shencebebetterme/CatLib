/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:59:07 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralGram
public import CatLib.Models.SlTwo.Fusion
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Integral Gram certificate for the E₆ vacuum block -/

@[expose] public section
namespace CatLib.SlTwo
open Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- Columns of the candidate restriction matrix, indexed by six vertices. -/
def e6Induction : Matrix (Fin 11) (Fin 6) ℤ :=
  !![1,0,0,0,0,0;
     0,1,0,0,0,0;
     0,0,1,0,0,0;
     0,0,0,1,1,0;
     0,0,1,0,0,1;
     0,1,0,1,0,0;
     1,0,1,0,0,0;
     0,1,0,0,1,0;
     0,0,1,0,0,0;
     0,0,0,1,0,0;
     0,0,0,0,0,1]

/-- Representatives of the six vertices as virtual free modules. -/
def e6Sections : Matrix (Fin 6) (Fin 11) ℤ :=
  !![1,0,0,0,0,0,0,0,0,0,0;
     0,1,0,0,0,0,0,0,0,0,0;
     0,0,1,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,1,0;
     0,-1,0,0,0,0,0,1,0,0,0;
     0,0,0,0,0,0,0,0,0,0,1]

private theorem sections_left : ∀ i j : Fin 6, (e6Sections * e6Induction) i j =
    if i=j then 1 else 0 := by decide +kernel

theorem e6Sections_left : e6Sections * e6Induction = 1 :=
  Matrix.ext fun i j => (sections_left i j).trans Matrix.one_apply.symm

theorem e6Induction_gram : ∀ i j : Fin 11, (e6Induction * e6Inductionᵀ) i j =
    (fusion 10 j 0 i : ℤ) + fusion 10 j 6 i := by
  decide +kernel

end CatLib.SlTwo
