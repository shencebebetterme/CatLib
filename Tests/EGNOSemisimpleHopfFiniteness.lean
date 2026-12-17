/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:22:32 +08:00
-/
import CatLib.FusionCategory.Finiteness.SemisimpleHopf

open CatLib.FiniteHopfAlgebra

example (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ) :
    Finite (SemisimpleClasses k d) := finite_semisimple_classes k d

#check CatLib.FiniteModuleRep.fusionMultiplicity_le_cube
#check finite_rep_categories
#check finite_semisimple_family
#print axioms finite_rep_categories
#print axioms finite_semisimple_family
#print axioms finite_semisimple_classes
