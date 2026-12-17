/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:35:05 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.ShortGraph

/-! # The E₈ adjoint graph

There are 120 positive roots in descending height order (indices
0 through 119), eight zero-weight vectors indexed by the simple
roots (indices 120 through 127), and the opposite roots in reverse
order. The table below records the neighbor of each positive root
for each color. The kernel verifies the path identities before
specialization.
-/

@[expose] public section
namespace CatLib.QuantumGroup.E8Vector
open Lusztig

/-- Neighbor by color. Each block of ten rows is indexed by positive
root number in row-major order. A fixed point has no arrow. The entry
`120 + i` connects the simple root of color `i` to its zero vertex. -/
def table : Fin 8 → Fin 10 → Fin 12 → Fin 248
  | 0 =>
    ![![  0,  1,  2,  3,  4,  5,  6,  9, 10,  7,  8, 12],
      ![ 11, 15, 14, 13, 18, 17, 16, 22, 20, 21, 19, 27],
      ![ 24, 25, 26, 23, 28, 29, 30, 31, 32, 33, 34, 35],
      ![ 36, 37, 38, 39, 40, 46, 42, 43, 44, 45, 41, 52],
      ![ 48, 49, 50, 51, 47, 58, 59, 55, 56, 57, 53, 54],
      ![ 64, 65, 62, 63, 60, 61, 70, 71, 72, 69, 66, 67],
      ![ 68, 77, 79, 80, 76, 73, 78, 74, 75, 85, 87, 88],
      ![ 84, 81, 86, 82, 83, 93, 95, 91, 92, 89, 94, 90],
      ![101,103, 98, 99,100, 96,102, 97,109,105,106,107],
      ![108,104,110,117,112,113,114,115,116,111,118,120]]
  | 1 =>
    ![![  0,  1,  2,  3,  4,  6,  5,  8,  7, 10,  9, 11],
      ![ 12, 13, 14, 15, 16, 17, 18, 19, 24, 21, 22, 23],
      ![ 20, 28, 26, 27, 25, 32, 33, 31, 29, 30, 37, 38],
      ![ 36, 34, 35, 43, 44, 41, 42, 39, 40, 50, 46, 47],
      ![ 48, 49, 45, 57, 52, 53, 54, 55, 56, 51, 58, 59],
      ![ 60, 61, 62, 63, 64, 65, 73, 67, 68, 69, 77, 71],
      ![ 72, 66, 81, 75, 76, 70, 84, 85, 80, 74, 89, 83],
      ![ 78, 79, 92, 93, 88, 82, 96, 91, 86, 87,100,101],
      ![ 90,104, 98, 99, 94, 95,108,109, 97,105,106,107],
      ![102,103,116,111,112,113,114,115,110,117,121,119]]
  | 2 =>
    ![![  0,  1,  2,  3,  4,  7,  8,  5,  6,  9, 10, 11],
      ![ 14, 13, 12, 17, 16, 15, 21, 19, 20, 18, 26, 23],
      ![ 24, 25, 22, 31, 28, 29, 30, 27, 32, 33, 34, 35],
      ![ 41, 37, 38, 39, 40, 36, 47, 43, 44, 45, 46, 42],
      ![ 53, 54, 50, 51, 52, 48, 49, 60, 61, 57, 58, 59],
      ![ 55, 56, 67, 68, 64, 65, 66, 62, 63, 75, 78, 71],
      ![ 72, 73, 74, 69, 83, 84, 70, 86, 80, 81, 82, 76],
      ![ 77, 92, 79, 94, 88, 89, 90, 91, 85,100, 87,102],
      ![ 96, 97, 98, 99, 93,108, 95,110,104,105,106,107],
      ![101,116,103,119,112,113,114,115,109,122,118,111]]
  | 3 =>
    ![![  0,  1,  2,  3,  5,  4,  6,  7, 11,  9, 12,  8],
      ![ 10, 13, 14, 15, 16, 20, 18, 19, 17, 25, 22, 23],
      ![ 24, 21, 30, 27, 28, 29, 26, 35, 36, 33, 34, 31],
      ![ 32, 42, 38, 39, 40, 41, 37, 48, 49, 45, 46, 47],
      ![ 43, 44, 56, 51, 52, 53, 54, 55, 50, 63, 58, 59],
      ![ 66, 61, 62, 57, 70, 65, 60, 74, 68, 69, 64, 79],
      ![ 72, 73, 67, 82, 76, 77, 78, 71, 87, 81, 75, 90],
      ![ 91, 85, 86, 80, 95, 89, 83, 84, 99, 93, 94, 88],
      ![ 96, 97, 98, 92,107,101,102,103,111,105,106,100],
      ![115,117,118,104,112,113,114,108,123,109,110,119]]
  | 4 =>
    ![![  0,  1,  2,  4,  3,  5,  6,  7,  8,  9, 10, 13],
      ![ 15, 11, 17, 12, 16, 14, 18, 19, 20, 21, 22, 23],
      ![ 24, 29, 26, 27, 32, 25, 34, 31, 28, 37, 30, 40],
      ![ 36, 33, 44, 39, 35, 41, 42, 43, 38, 45, 46, 47],
      ![ 55, 49, 50, 51, 52, 60, 54, 48, 62, 57, 64, 59],
      ![ 53, 67, 56, 69, 58, 71, 66, 61, 75, 63, 70, 65],
      ![ 80, 73, 74, 68, 76, 77, 78, 79, 72, 81, 82, 83],
      ![ 84, 85, 86, 87, 88, 89, 97, 98, 92, 93, 94,103],
      ![104, 90, 91,106,100,109,110, 95, 96,105, 99,114],
      ![116,101,102,111,112,113,107,124,108,117,118,119]]
  | 5 =>
    ![![  0,  1,  3,  2,  4,  5,  6,  7,  8,  9, 10, 11],
      ![ 12, 16, 14, 18, 13, 21, 15, 19, 25, 17, 22, 23],
      ![ 28, 20, 26, 27, 24, 29, 30, 31, 32, 33, 39, 35],
      ![ 36, 43, 38, 34, 45, 41, 48, 37, 50, 40, 46, 53],
      ![ 42, 56, 44, 51, 58, 47, 61, 55, 49, 57, 52, 65],
      ![ 60, 54, 62, 63, 64, 59, 66, 67, 68, 76, 70, 71],
      ![ 72, 73, 74, 83, 69, 77, 78, 79, 88, 81, 90, 75],
      ![ 84, 85, 86, 95, 80, 96, 82, 91, 92,101,102, 87],
      ![ 89, 97,105, 99,108, 93, 94,103,104, 98,113,115],
      ![100,109,110,111,112,106,125,107,116,117,118,119]]
  | 6 =>
    ![![  0,  2,  1,  3,  4,  5,  6,  7,  8,  9, 10, 11],
      ![ 12, 13, 14, 15, 19, 17, 22, 16, 20, 26, 18, 23],
      ![ 24, 30, 21, 27, 33, 34, 25, 31, 37, 28, 29, 35],
      ![ 42, 32, 38, 39, 40, 47, 36, 43, 44, 51, 52, 41],
      ![ 48, 49, 57, 45, 46, 53, 54, 55, 63, 50, 58, 59],
      ![ 60, 68, 69, 56, 64, 72, 66, 75, 61, 62, 70, 80],
      ![ 65, 73, 82, 67, 76, 77, 78, 87, 71, 89, 74, 83],
      ![ 84, 93, 94, 79, 88, 81, 90, 91,100, 85, 86, 95],
      ![ 96, 97, 98,107, 92,101,102,103,104,112,114, 99],
      ![108,109,110,111,105,126,106,115,116,117,118,119]]
  | 7 =>
    ![![  1,  0,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11],
      ![ 12, 13, 14, 15, 16, 17, 18, 23, 20, 21, 27, 19],
      ![ 24, 25, 31, 22, 28, 29, 35, 26, 32, 38, 40, 30],
      ![ 36, 44, 33, 45, 34, 41, 49, 50, 37, 39, 46, 54],
      ![ 56, 42, 43, 51, 59, 61, 47, 62, 48, 57, 65, 52],
      ![ 67, 53, 55, 63, 71, 58, 74, 60, 68, 69, 79, 64],
      ![ 72, 81, 66, 75, 76, 85, 86, 70, 80, 73, 82, 83],
      ![ 92, 77, 78, 87, 88, 89, 90, 99, 84, 93, 94, 95],
      ![ 96, 97,106, 91,100,101,102,103,104,113, 98,107],
      ![108,109,110,111,127,105,114,115,116,117,118,119]]

def neighbor (i : Fin 8) (a : Fin 248) : Fin 248 :=
  table i ⟨a.val / 12 % 10, by omega⟩ ⟨a.val % 12, by omega⟩

/-- The involution negating weights and fixing the zero vertices. -/
def opposite (a : Fin 248) : Fin 248 :=
  if 120 ≤ a.val ∧ a.val < 128 then a else ⟨247-a.val, by omega⟩

def positive (a : Fin 248) (i : Fin 8) : ℤ :=
  let b := neighbor i a
  if b < a then -1 else if b = a then 0 else if b.val < 120 then 1 else 2

def label (a : Fin 248) (i : Fin 8) : ℤ :=
  if a.val < 120 then positive a i
  else if a.val < 128 then 0
  else -positive (opposite a) i

def simple : Fin 8 → Fin 248 := ![119,118,117,116,115,114,113,112]

def up (a : Fin 248) (i : Fin 8) : Option (Fin 248 × ℕ) :=
  if a.val < 120 then
    let b := neighbor i a
    if b < a then some (b,0) else none
  else if a.val < 128 then
    let j : Fin 8 := ⟨a.val % 8, by omega⟩
    if i = j then some (simple i,1)
    else if CartanMatrix.E 8 i j = -1 then some (simple i,0)
    else none
  else
    let c := opposite a
    let b := neighbor i c
    if c < b then some (opposite b,0) else none

/-- Lowering is obtained from raising by negating the weights. -/
def arrow : Half → Fin 8 → Fin 248 → ShortGraph.State (Fin 248)
  | .pos, i, a => up a i
  | .neg, i, a => (up (opposite a) i).map fun b => (opposite b.1,b.2)

def graph : ShortGraph (Fin 8) (Fin 248) := ⟨7,label,arrow⟩

private instance (s : Half) (i j : Fin 8) (a : Fin 248) :
    Decidable (graph.Bond (fun _ => 1) (CartanMatrix.E 8).transpose s i j a) := by
  unfold ShortGraph.Bond ShortGraph.Scaled
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem valid : graph.Valid (fun _ => 1) (CartanMatrix.E 8).transpose where
  coord := by intro s; cases s <;> decide +kernel
  twice := by intro s; cases s <;> decide +kernel
  cube := by intro s; cases s <;> decide +kernel
  comm := by decide +kernel
  cross := by decide +kernel
  bond := by intro s; cases s <;> decide +kernel

end CatLib.QuantumGroup.E8Vector
