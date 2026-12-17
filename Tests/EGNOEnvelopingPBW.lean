/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:02:02 +08:00
-/
import CatLib.HopfAlgebra.EnvelopingPBW

/-! PBW degree one applies to all fields, with no finite-dimensionality assumption. -/

open UniversalEnvelopingAlgebra

example (k L : Type*) [Field k] [LieRing L] [LieAlgebra k L] :
    Function.Injective (ι k (L := L)) := ι_injective k L

#check Ordered.action_lie
#check Ordered.representation_injective
#check ι_injective

#print axioms Ordered.action_lie
#print axioms Ordered.representation_injective
#print axioms ι_injective
