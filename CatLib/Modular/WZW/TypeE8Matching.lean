/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:52:57 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE8Cartan

/-! # The matching of total weight θ in the E₈ adjoint square

There are 56 ordered pairs of roots adding to θ. The two remaining
pairs use θ and one chosen zero vector. The finite certificate records
which simple raising terms cancel and the required coefficient change.
-/

@[expose] public section
namespace CatLib.WZW.TypeE8.Matching
open QuantumGroup QuantumGroup.E8Vector
set_option maxHeartbeats 2700000
set_option maxRecDepth 4096

/-- Entry 57 denotes the chosen zero vector. -/
def vertex : Fin 58 → Fin 248 :=
  ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
      20,21,22,24,25,26,28,29,30,32,33,34,36,37,39,41,42,43,46,47,
      48,52,53,55,58,60,64,66,70,73,77,78,84,91,98,105,112,120]

def other : Fin 58 → Fin 58 :=
  ![57,56,55,54,53,52,51,50,48,49,47,46,45,44,43,42,41,40,39,38,
      37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,
      17,16,15,14,13,12,11,10,8,9,7,6,5,4,3,2,1,0]

def height : Fin 58 → ℕ :=
  ![29,28,27,26,25,24,23,23,22,22,21,21,20,20,19,19,19,18,18,18,
      17,17,17,16,16,16,15,15,15,14,14,14,13,13,13,12,12,12,11,11,
      11,10,10,10,9,9,8,8,7,7,6,6,5,4,3,2,1,0]

/-- The endpoint θ carries one extra torus factor. -/
def power (j : Fin 58) : ℤ := (height j : ℤ) + if j = 0 then 1 else 0

def exchange : Fin 8 → Fin 58 → Fin 58 :=
  ![![0,1,2,3,4,5,6,9,10,7,8,12,11,15,14,13,18,17,16,22,
      20,21,19,23,24,25,26,27,28,29,30,31,32,33,34,38,36,37,35,41,
      40,39,44,43,42,46,45,48,47,50,49,51,52,53,54,55,56,57],
    ![0,1,2,3,4,6,5,8,7,10,9,11,12,13,14,15,16,17,18,19,
      23,21,22,20,26,25,24,29,30,27,28,33,32,31,37,35,36,34,38,39,
      40,41,42,43,44,45,46,49,50,47,48,52,51,53,54,55,56,57],
    ![0,1,2,3,4,7,8,5,6,9,10,11,14,13,12,17,16,15,21,19,
      20,18,25,23,24,22,26,27,28,29,30,31,35,33,34,32,39,37,38,36,
      42,41,40,45,44,43,46,47,51,49,52,48,50,53,54,55,56,57],
    ![0,1,2,3,5,4,6,7,11,9,12,8,10,13,14,15,16,20,18,19,
      17,24,22,23,21,28,26,27,25,32,30,31,29,36,34,35,33,40,38,39,
      37,41,42,43,44,47,48,45,46,49,50,51,53,52,54,55,56,57],
    ![0,1,2,4,3,5,6,7,8,9,10,13,15,11,17,12,16,14,18,19,
      20,21,22,23,27,25,29,24,31,26,33,28,32,30,34,35,36,37,38,39,
      43,41,45,40,46,42,44,47,48,49,50,51,52,54,53,55,56,57],
    ![0,1,3,2,4,5,6,7,8,9,10,11,12,16,14,18,13,21,15,19,
      24,17,22,26,20,25,23,27,28,29,30,34,32,37,31,35,40,33,38,42,
      36,44,39,43,41,45,46,47,48,49,50,51,52,53,55,54,56,57],
    ![0,2,1,3,4,5,6,7,8,9,10,11,12,13,14,15,19,17,22,16,
      20,25,18,23,28,21,30,31,24,33,26,27,36,29,34,39,32,37,41,35,
      40,38,42,43,44,45,46,47,48,49,50,51,52,53,54,56,55,57],
    ![1,0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,
      20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,
      40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,57,56]]

def degree (j : Fin 58) : Fin 8 → ℤ := label (vertex j)

theorem total : ∀ j, degree j + degree (other j) = degree 0 := by decide +kernel

theorem degree_one : ∀ j, degree j = degree 1 → j = 1 := by decide +kernel

theorem involutive : ∀ i j, exchange i (exchange i j) = j := by decide +kernel

def target (i : Fin 8) (j : Fin 58) : Option (Fin 248 × ℕ) :=
  if j = 57 then if i = 7 then some (simple i,0) else none
  else arrow .pos i (vertex j)

/-- A left raising term is paired with a right raising term. -/
theorem paired : ∀ i j,
    (target i j = none ∧ target i (other (exchange i j)) = none) ∨
    (target i j = some (vertex (exchange i j),0) ∧ exchange i j ≠ 57 ∧
      target i (other (exchange i j)) = some (vertex (other j),0) ∧ other j ≠ 57 ∧
      height (exchange i j) = height j + 1 ∧
      power (exchange i j) = power j + degree (other j) i) := by
  decide +kernel

end CatLib.WZW.TypeE8.Matching
