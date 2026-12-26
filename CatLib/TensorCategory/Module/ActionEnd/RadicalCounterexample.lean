/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:42:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Jacobson
public import CatLib.HopfAlgebra.Sweedler.CartanCounterexample

/-! # A counterexample to pointwise right exactness in Shimizu §6.2 -/

@[expose] public section
namespace CatLib.Sweedler
open CategoryTheory Limits
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid HopfIndicator.repFiniteTensor

/-- The pointwise radical fails to be right exact even in finite tensor categories. -/
theorem radical_counterexample (k : Type*) [Field k] [IsAlgClosed k] :
    ¬ PreservesFiniteColimits (Loewy.rad k (FiniteModuleRep k (Sweedler k))) :=
  fun h => nonsemisimple k (Loewy.semisimple_of_right_exact k h)

end CatLib.Sweedler
