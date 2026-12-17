/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:29:22 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Phase
public import CatLib.Modular.WZW.TypeE7Steps

/-! # Half-spin coordinates for colliding E₇ letters

For the six pairs of interest, exactly sixteen pairs of other
letters have opposite inner products with the two entries. These
sixteen letters are indexed by even subsets of five roots. Their
negatives correspond to the complementary odd subsets, modulo the
difference of the two initial letters. The identities below check
these finite tables against the Cartan coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7.Collision
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

def left : Fin 6 → Fin 28 := ![0,0,0,0,5,12]
def right : Fin 6 → Fin 28 := ![11,19,22,25,6,6]

def index : Fin 6 → Fin 28 → Fin 28 :=
  ![![12,16,14,13,21,18,15,24,23,20,17,27,26,19,22,25,0,11,1,2,3,4,5,6,7,8,9,10],
    ![5,16,8,7,21,18,9,24,23,20,10,27,26,11,22,25,0,19,1,2,3,4,6,12,13,14,15,17],
    ![4,14,8,6,21,15,9,24,23,17,10,27,26,11,19,25,0,22,1,2,3,5,7,12,13,16,18,20],
    ![3,13,7,6,18,15,9,24,20,17,10,27,26,11,19,22,0,25,1,2,4,5,8,12,14,16,21,23],
    ![12,24,27,26,25,23,21,13,22,20,18,14,16,15,17,19,5,6,0,1,2,3,4,7,8,9,10,11],
    ![5,24,27,26,25,23,21,7,22,20,18,8,16,9,10,11,12,6,0,1,2,3,4,13,14,15,17,19]]

def entry (c : Fin 6) (m : Fin 16) : Fin 28 := index c (m.castAdd 12)

theorem index_bijective (c : Fin 6) : Function.Bijective (index c) := by
  apply (Finite.injective_iff_bijective).mp
  have h : ∀ (d : Fin 6) (i j : Fin 28), index d i = index d j → i = j := by decide +kernel
  exact fun i j => h c i j

theorem index_last : ∀ c : Fin 6, index c 16 = left c ∧ index c 17 = right c ∧
    twicePair (eps (left c)) (right c) = twicePair (eps (right c)) (left c) ∧
    ∀ m : Fin 10, twicePair (eps (left c)) (index c (m.natAdd 18)) =
      twicePair (eps (right c)) (index c (m.natAdd 18)) := by decide +kernel

theorem entry_pair : ∀ (c : Fin 6) (m : Fin 16),
    (twicePair (eps (left c)) (entry c m) = 1 ∧ twicePair (eps (right c)) (entry c m) = -1) ∨
    (twicePair (eps (left c)) (entry c m) = -1 ∧ twicePair (eps (right c)) (entry c m) = 1) := by
  decide +kernel

/-- Doubled simple-root coordinates of the five directions. -/
def roots : Fin 6 → Fin 5 → Fin 7 → ℤ :=
  ![![![0,2,2,4,4,4,2], ![0,2,2,4,4,2,2], ![0,2,0,2,2,2,2],
    ![0,2,2,2,2,2,2], ![0,2,2,4,2,2,2]],
    ![![2,2,2,4,4,4,2], ![2,2,2,4,4,2,2], ![0,2,0,2,2,2,2],
    ![2,2,2,2,2,2,2], ![2,2,2,4,2,2,2]],
    ![![2,2,4,4,4,4,2], ![2,2,4,4,4,2,2], ![0,2,2,2,2,2,2],
    ![2,2,2,2,2,2,2], ![2,2,4,4,2,2,2]],
    ![![2,2,4,6,4,4,2], ![2,2,4,6,4,2,2], ![0,2,2,4,2,2,2],
    ![2,2,2,4,2,2,2], ![2,2,4,4,2,2,2]],
    ![![0,2,0,0,0,0,0], ![0,2,0,2,0,0,0], ![0,2,0,2,2,0,0],
    ![0,2,0,2,2,2,0], ![0,2,0,2,2,2,2]],
    ![![0,2,0,0,0,0,0], ![0,2,0,2,0,0,0], ![0,2,0,2,2,0,0],
    ![0,2,0,2,2,2,0], ![0,2,0,2,2,2,2]]]

theorem root_bound : ∀ (c : Fin 6) (l : Fin 5), roots c l 1 = 2 ∧ ∀ i : Fin 7,
    0 ≤ roots c l i ∧ roots c l i ≤ 2 * E₇.comark i := by decide +kernel

def mask : Fin 16 → Fin 5 → ℤ :=
  ![![0,0,0,0,0], ![0,0,0,1,1], ![0,0,1,0,1], ![0,0,1,1,0],
    ![0,1,0,0,1], ![0,1,0,1,0], ![0,1,1,0,0], ![0,1,1,1,1],
    ![1,0,0,0,1], ![1,0,0,1,0], ![1,0,1,0,0], ![1,0,1,1,1],
    ![1,1,0,0,0], ![1,1,0,1,1], ![1,1,1,0,1], ![1,1,1,1,0]]

def correction : Fin 16 → ℤ :=
  ![0,1,1,1,1,1,1,2,1,1,1,2,1,2,2,2]

def vertex (b : ℤ) (r t : Fin 5 → ℤ) : ℤ :=
  b - r 0 * t 0 - r 1 * t 1 - r 2 * t 2 - r 3 * t 3 - r 4 * t 4

theorem vertex_coeff : ∀ (c : Fin 6) (m : Fin 16) (i : Fin 7),
    vertex (simpleCoeff (entry c 0) i) (fun l => roots c l i) (mask m) +
      correction m * (simpleCoeff (left c) i - simpleCoeff (right c) i) =
      twicePair (eps (left c)) (entry c m) * simpleCoeff (entry c m) i := by
  decide +kernel

theorem opposite_coeff : ∀ (c : Fin 6) (i : Fin 7),
    vertex (2 * simpleCoeff (entry c 0) i) (fun l => roots c l i) (fun _ => 1) =
      -2 * (simpleCoeff (left c) i - simpleCoeff (right c) i) := by
  decide +kernel

end CatLib.WZW.TypeE7.Collision
