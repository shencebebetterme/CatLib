/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:42:17 +08:00
-/
module

public import CatLib.Modular.WZW.TypeDReflection
public import CatLib.Modular.WZW.TypeDVectorProbe
public import CatLib.Modular.WZW.FirstWallSteps
public import CatLib.Modular.WZW.ProbeComparison

/-! # The vector test at level one in type D

A nonzero-dimensional simple must have the prescribed vector probe
by symmetry of the Hopf link and rotation of the vacuum. This determines
the letter sum at every interior label and detects the first wall.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeD
open DynkinType CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {n : ℕ} (hn : 4 ≤ n)
local notation "T" => D n hn
local notation "V" => vector hn (k := 1) le_rfl
local notation "U" => spinNode hn true
local notation "W" => spinNode hn false

theorem closed_rotation (a : Weight (T) 2) :
    (T).probeValue 1 (a.closedModule le_rfl) (V).val =
      (-1 : ℂ) ^ (a.val (U) + a.val (W)) * (T).probeValue 1 (a.closedModule le_rfl) 0 := by
  obtain ⟨w,hw⟩ := rotation hn 1
  rw [← centralPhase_vector hn a.val]
  have : Simple (a.closedModule le_rfl) := a.simple_closed le_rfl
  exact (T).probeValue_rotation 1 (a.closedModule le_rfl) a.val _ (a.closedVector_highest le_rfl)
    w _ (coweight hn _) hw

theorem interior_one_sum (a : Weight (T) 1) :
    ∑ j, y hn 1 a.val j = (∑ j, y hn 1 0 j) * (-1 : ℂ) ^ (a.val (U) + a.val (W)) := by
  let b : Weight (T) 2 := ⟨a.val, Nat.le_succ_of_le a.property⟩
  have h := closed_pairing (k := 1) le_rfl b (V)
  rw [closed_rotation hn b, ← mul_assoc, mul_comm _ ((T).probeValue 1 (b.closedModule le_rfl) 0),
    vector_probe hn le_rfl, vector_probe hn le_rfl] at h
  exact mul_left_cancel₀ (probeValue_ne_zero a) h

theorem firstWall_one
    (ne : ∀ a : Weight (T) 2, (T).level a.val = 2 →
      ∑ j, y hn 1 a.val j ≠ (∑ j, y hn 1 0 j) * (-1 : ℂ) ^ (a.val (U) + a.val (W))) :
    (T).FirstWallVanishing 1 le_rfl := by
  intro a ha
  refine closed_dim_zero_of_probe le_rfl a (V) (closed_rotation hn a) ?_
  rw [vector_probe hn le_rfl, vector_probe hn le_rfl]
  exact ne a ha

end CatLib.WZW.TypeD
