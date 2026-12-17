/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:28:05 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortGraph

/-! # The F₄ short-root graph

The graph has the 24 short roots in Dynkin coordinates and two
weight-zero vertices 12 and 13, indexed by short nodes 2 and 3.
At a nonzero weight an arrow shifts by the corresponding simple
root. At zero the arrow out of its own node carries coefficient [2]
and the arrow out of the other short node carries coefficient 1.
-/

@[expose] public section
namespace CatLib.QuantumGroup.F4Vector
open Lusztig

def label : Fin 26 → Fin 4 → ℤ :=
  ![![0,0,0,1],
    ![0,0,1,-1],
    ![0,1,-1,0],
    ![1,-1,1,0],
    ![-1,0,1,0],
    ![1,0,-1,1],
    ![-1,1,-1,1],
    ![1,0,0,-1],
    ![0,-1,1,1],
    ![-1,1,0,-1],
    ![0,0,-1,2],
    ![0,-1,2,-1],
    ![0,0,0,0],
    ![0,0,0,0],
    ![0,0,1,-2],
    ![0,1,-2,1],
    ![0,1,-1,-1],
    ![1,-1,0,1],
    ![1,-1,1,-1],
    ![-1,0,0,1],
    ![-1,0,1,-1],
    ![1,0,-1,0],
    ![-1,1,-1,0],
    ![0,-1,1,0],
    ![0,0,-1,1],
    ![0,0,0,-1]]

/-- Each entry records the destination and exponent of [2]. -/
def arrow : Half → Fin 4 → Fin 26 → ShortGraph.State (Fin 26)
  | .pos, 0 =>
    ![none, none, none, none, some (3,0), none,
      some (5,0), none, none, some (7,0), none, none,
      none, none, none, none, none, none, none,
      some (17,0), some (18,0), none, some (21,0), none, none, none]
  | .pos, 1 =>
    ![none, none, none, some (2,0), none, none,
      none, none, some (6,0), none, none, some (9,0),
      none, none, none, none, none, some (15,0), some (16,0),
      none, none, none, none, some (22,0), none, none]
  | .pos, 2 =>
    ![none, none, some (1,0), none, none, some (3,0),
      some (4,0), none, none, none, some (8,0), none,
      some (11,1), some (11,0), none, some (12,0), some (14,0), none, none,
      none, none, some (18,0), some (20,0), none, some (23,0), none]
  | .pos, 3 =>
    ![none, some (0,0), none, none, none, none,
      none, some (5,0), none, some (6,0), none, some (8,0),
      some (10,0), some (10,1), some (13,0), none, some (15,0), none, some (17,0),
      none, some (19,0), none, none, none, none, some (24,0)]
  | .neg, 0 =>
    ![none, none, none, some (4,0), none, some (6,0),
      none, some (9,0), none, none, none, none,
      none, none, none, none, none, some (19,0), some (20,0),
      none, none, some (22,0), none, none, none, none]
  | .neg, 1 =>
    ![none, none, some (3,0), none, none, none,
      some (8,0), none, none, some (11,0), none, none,
      none, none, none, some (17,0), some (18,0), none, none,
      none, none, none, some (23,0), none, none, none]
  | .neg, 2 =>
    ![none, some (2,0), none, some (5,0), some (6,0), none,
      none, none, some (10,0), none, none, some (12,0),
      some (15,1), some (15,0), some (16,0), none, none, none, some (21,0),
      none, some (22,0), none, none, some (24,0), none, none]
  | .neg, 3 =>
    ![some (1,0), none, none, none, none, some (7,0),
      some (9,0), none, some (11,0), none, some (13,0), none,
      some (14,0), some (14,1), none, some (16,0), none, some (18,0), none,
      some (20,0), none, none, none, none, some (25,0), none]

def graph : ShortGraph (Fin 4) (Fin 26) := ⟨3,label,arrow⟩

private instance (s : Half) (i j : Fin 4) (a : Fin 26) :
    Decidable (graph.Bond ![2,2,1,1] CartanMatrix.F₄.transpose s i j a) := by
  unfold ShortGraph.Bond ShortGraph.Scaled
  infer_instance

/-- Check the path relations directly in the kernel, before any field is chosen. -/
theorem valid : graph.Valid ![2,2,1,1] CartanMatrix.F₄.transpose where
  coord := by intro s; cases s <;> decide +kernel
  twice := by intro s; cases s <;> decide +kernel
  cube := by intro s; cases s <;> decide +kernel
  comm := by decide +kernel
  cross := by decide +kernel
  bond := by intro s; cases s <;> decide +kernel

end CatLib.QuantumGroup.F4Vector
