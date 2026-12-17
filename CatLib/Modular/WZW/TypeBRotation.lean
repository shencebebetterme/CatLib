/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:54:13 +08:00
-/
module

public import CatLib.Modular.WZW.TypeBCentral
public import CatLib.Modular.WZW.TypeBVector
public import CatLib.Modular.WZW.FirstWallSteps
public import CatLib.Modular.WZW.ProbeComparison

/-! # The vector test at level one in type B

A nonzero-dimensional simple must have the prescribed vector probe
by symmetry of the Hopf link and rotation of the vacuum. This determines
the letter sum at every interior label and detects the first wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open DynkinType CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n : ℕ} (hn : 2 ≤ n)
local notation "T" => B n hn
local notation "V" => vector hn (k := 1) le_rfl
local notation "U" => spinNode hn

theorem interior_one_sum (a : Weight (T) 1) :
    1 + ∑ j, y hn 1 a.val j = (1 + ∑ j, y hn 1 0 j) * (-1 : ℂ) ^ a.val (U) := by
  let b : Weight (T) 2 := ⟨a.val, Nat.le_succ_of_le a.property⟩
  have h := closed_pairing (k := 1) le_rfl b (V)
  rw [closed_rotation hn b, ← mul_assoc, mul_comm _ ((T).probeValue 1 (b.closedModule le_rfl) 0),
    vector_probe hn le_rfl, vector_probe hn le_rfl] at h
  exact mul_left_cancel₀ (probeValue_ne_zero a) h

theorem firstWall_one
    (ne : ∀ a : Weight (T) 2, (T).level a.val = 2 →
      1 + ∑ j, y hn 1 a.val j ≠ (1 + ∑ j, y hn 1 0 j) * (-1 : ℂ) ^ a.val (U)) :
    (T).FirstWallVanishing 1 le_rfl := by
  intro a ha
  refine closed_dim_zero_of_probe le_rfl a (V) (closed_rotation hn a) ?_
  rw [vector_probe hn le_rfl, vector_probe hn le_rfl]
  exact ne a ha

end CatLib.WZW.TypeB
