/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:51:47 +08:00
-/
import CatLib.HopfAlgebra.YetterDrinfeld.TensorCategory

open CatLib CategoryTheory MonoidalCategory
open CatLib.YetterDrinfeldModule

universe u
variable (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K] (h : HasBijectiveAntipode k K)

#check CatLib.TensorCategory.center
#check YetterDrinfeldModule.unit_scalars
#check YetterDrinfeldModule.tensorCategory

noncomputable example : TensorCategory k (YetterDrinfeldModule k K) := tensorCategory k K h

example : (tensorCategory k K h).monoidal = monoidalCategory k K h := rfl

example : letI := tensorCategory k K h
    Nonempty (equivalence k K h).functor.Monoidal := ⟨fromCenterMonoidal k K h⟩

example : letI := tensorCategory k K h
    IsTensorCategory k (YetterDrinfeldModule k K) := by
  let := tensorCategory k K h
  infer_instance

#print axioms CatLib.TensorCategory.center
#print axioms CatLib.YetterDrinfeldModule.unit_scalars
#print axioms CatLib.YetterDrinfeldModule.tensorCategory
