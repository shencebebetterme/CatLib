/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:38:06 +08:00
-/
module

public import CatLib.LinearAlgebra.IntegralGram
public import CatLib.Models.SlTwo.Fusion
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Integral Gram certificate for the E₇ regular module -/

@[expose] public section
namespace CatLib.SlTwo
open Matrix
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

/-- Columns of the candidate restriction matrix, indexed by seven vertices. -/
def e7Induction : Matrix (Fin 17) (Fin 7) ℤ :=
  !![1,0,0,0,0,0,0;
     0,1,0,0,0,0,0;
     0,0,1,0,0,0,0;
     0,0,0,1,0,0,0;
     0,0,0,0,1,0,1;
     0,0,0,1,0,1,0;
     0,0,1,0,1,0,0;
     0,1,0,1,0,0,0;
     1,0,1,0,0,0,1;
     0,1,0,1,0,0,0;
     0,0,1,0,1,0,0;
     0,0,0,1,0,1,0;
     0,0,0,0,1,0,1;
     0,0,0,1,0,0,0;
     0,0,1,0,0,0,0;
     0,1,0,0,0,0,0;
     1,0,0,0,0,0,0]

/-- Representatives of the seven vertices as virtual free modules. -/
def e7Sections : Matrix (Fin 7) (Fin 17) ℤ :=
  !![1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0;
     0,0,0,-1,0,1,0,0,0,0,0,0,0,0,0,0,0;
     0,0,1,0,1,0,-1,0,0,0,0,0,0,0,0,0,0]

private theorem sections_left : ∀ i j : Fin 7, (e7Sections * e7Induction) i j =
    if i=j then 1 else 0 := by decide +kernel

theorem e7Sections_left : e7Sections * e7Induction = 1 :=
  Matrix.ext fun i j => (sections_left i j).trans Matrix.one_apply.symm

theorem e7Induction_gram : ∀ i j : Fin 17, (e7Induction * e7Inductionᵀ) i j =
    (fusion 16 j 0 i : ℤ) + (fusion 16 j 8 i + fusion 16 j 16 i) := by
  decide +kernel

end CatLib.SlTwo
