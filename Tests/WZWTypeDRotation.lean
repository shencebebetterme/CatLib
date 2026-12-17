/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:43:49 +08:00
-/
import CatLib.Modular.WZW.TypeDRotation
import CatLib.Modular.WZW.TypeDVectorClosure

/-! # The vector current detects first-wall vanishing in type D -/

open CatLib CatLib.WZW TypeD
noncomputable section
variable {n : ℕ} (hn : 4 ≤ n)
local notation "T" => DynkinType.D n hn

example (h : (T).LongestAction 1)
    (ne : ∀ a : Weight (T) 2, (T).level a.val = 2 →
      ∑ j, y hn 1 a.val j ≠ (∑ j, y hn 1 0 j) *
        (-1 : ℂ) ^ (a.val (spinNode hn true) + a.val (spinNode hn false))) :
    h.SurvivingClosed :=
  h.survivingClosed_one_of_firstWall (firstWall_one hn ne)

#print axioms TypeD.vector_probe
#print axioms TypeD.rotation
#print axioms TypeD.centralPhase_vector
#print axioms TypeD.closed_rotation
#print axioms TypeD.interior_one_sum
#print axioms TypeD.firstWall_one
