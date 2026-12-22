/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 17:49:09 +08:00
-/
module

public import CatLib.Models.WZW.Fields.AdjointOrbit

/-! # The 72 roots of E₆ and the diagonal wall counts -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE6
open DynkinType AdjointOrbit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

/-- Simple coroot coordinates, in breadth-first order from the highest root.
Closure under each simple reflection and uniqueness are checked below. -/
def roots : Fin 72 → Fin 6 → ℤ :=
  ![![0,1,0,0,0,0],
    ![0,-1,0,1,0,0],
    ![0,0,1,-1,1,0],
    ![1,0,-1,0,1,0],
    ![0,0,1,0,-1,1],
    ![-1,0,0,0,1,0],
    ![1,0,-1,1,-1,1],
    ![0,0,1,0,0,-1],
    ![-1,0,0,1,-1,1],
    ![1,1,0,-1,0,1],
    ![1,0,-1,1,0,-1],
    ![-1,1,1,-1,0,1],
    ![-1,0,0,1,0,-1],
    ![1,-1,0,0,0,1],
    ![1,1,0,-1,1,-1],
    ![-1,-1,1,0,0,1],
    ![0,1,-1,0,0,1],
    ![-1,1,1,-1,1,-1],
    ![1,-1,0,0,1,-1],
    ![1,1,0,0,-1,0],
    ![0,-1,-1,1,0,1],
    ![-1,-1,1,0,1,-1],
    ![0,1,-1,0,1,-1],
    ![-1,1,1,0,-1,0],
    ![1,-1,0,1,-1,0],
    ![0,0,0,-1,1,1],
    ![0,-1,-1,1,1,-1],
    ![-1,-1,1,1,-1,0],
    ![0,1,-1,1,-1,0],
    ![1,0,1,-1,0,0],
    ![0,0,0,0,-1,2],
    ![0,0,0,-1,2,-1],
    ![0,-1,-1,2,-1,0],
    ![-1,0,2,-1,0,0],
    ![0,2,0,-1,0,0],
    ![2,0,-1,0,0,0],
    ![0,0,0,0,1,-2],
    ![0,0,0,1,-2,1],
    ![0,1,1,-2,1,0],
    ![1,0,-2,1,0,0],
    ![0,-2,0,1,0,0],
    ![-2,0,1,0,0,0],
    ![0,0,0,1,-1,-1],
    ![0,1,1,-1,-1,1],
    ![0,-1,1,-1,1,0],
    ![1,1,-1,-1,1,0],
    ![-1,0,-1,1,0,0],
    ![0,1,1,-1,0,-1],
    ![0,-1,1,0,-1,1],
    ![1,1,-1,0,-1,1],
    ![1,-1,-1,0,1,0],
    ![-1,1,0,-1,1,0],
    ![0,-1,1,0,0,-1],
    ![1,1,-1,0,0,-1],
    ![1,-1,-1,1,-1,1],
    ![-1,1,0,0,-1,1],
    ![-1,-1,0,0,1,0],
    ![1,-1,-1,1,0,-1],
    ![-1,1,0,0,0,-1],
    ![-1,-1,0,1,-1,1],
    ![1,0,0,-1,0,1],
    ![-1,-1,0,1,0,-1],
    ![1,0,0,-1,1,-1],
    ![-1,0,1,-1,0,1],
    ![-1,0,1,-1,1,-1],
    ![1,0,0,0,-1,0],
    ![0,0,-1,0,0,1],
    ![0,0,-1,0,1,-1],
    ![-1,0,1,0,-1,0],
    ![0,0,-1,1,-1,0],
    ![0,1,0,-1,0,0],
    ![0,-1,0,0,0,0]]

theorem root_system : AdjointOrbit E₆ roots := by
  constructor <;> decide +kernel

theorem wall_counts :
    wallCount E₆ roots 0 false = 6 ∧
    wallCount E₆ roots ![1,0,0,0,0,1] false = 4 ∧
    wallCount E₆ roots ![1,0,0,0,0,1] true = 5 := by decide +kernel

end CatLib.WZW.TypeE6
