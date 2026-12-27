/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:21:48 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.LocalCocycle
public import CatLib.BraidGroup.Configuration.Covering
public import CatLib.BraidGroup.Words

/-! # Reading an Artin braid from an unordered motion

Use the positive lift of the inverse rank permutation, so the first path contributes
the left factor. Only refinements matter in the definition of the local cocycle.
-/

@[expose] public section

open Equiv Filter CatLib.Garside.Perm CatLib.ArtinBraid


namespace CatLib.PlaneConfiguration

noncomputable section
variable {m : ℕ}

def liftPerm (p : Perm (Fin (m+1))) : GroupOn (m+1) :=
  permBraid (fun i : Fin m => GroupOn.σ (n := m+1) i) p

lemma generatorRel :
    BraidRel (fun i : Fin m => GroupOn.σ (n := m+1) i) :=
  ⟨fun _ _ h => GroupOn.σ_comm h, fun _ _ h => GroupOn.σ_braid h⟩

def readStep (x y : Unordered (m+1)) := liftPerm (change x y)⁻¹

theorem readStep_local : IsLocalCocycle (readStep (m := m)) where
  self x := by simp [readStep, liftPerm, permBraid_one generatorRel]
  trans x := by
    filter_upwards [eventually_change x] with y h
    filter_upwards [eventually_change y] with z k
    unfold readStep liftPerm
    rw [change_trans h k, mul_inv_rev]
    exact permBraid_mul generatorRel (h.additive k)

end
end CatLib.PlaneConfiguration
