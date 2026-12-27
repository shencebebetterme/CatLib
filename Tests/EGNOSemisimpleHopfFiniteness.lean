/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:22:32 +08:00
-/
import CatLib.FusionCategory.Finiteness.HopfRank

open CatLib.FiniteHopfAlgebra

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (d : ℕ) :
    Finite (SemisimpleClasses k d) := finite_semisimple_classes k d

#check CatLib.FiniteModuleRep.fusionMultiplicity_le_cube
#check finite_rep_categories
#check finite_semisimple_family
#print axioms finite_rep_categories
#print axioms finite_semisimple_family
#print axioms finite_semisimple_classes

-- Fix the number of simples instead of the dimension.
example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) :
    Finite (SemisimpleRankClasses k n) := finite_semisimple_rank_classes k n

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] (n : ℕ) :
    Finite (CatLib.FiniteQuasiHopfAlgebra.SemisimpleRankClasses k n) :=
  CatLib.FiniteQuasiHopfAlgebra.finite_semisimple_rank_classes k n

#print axioms CatLib.FiniteModuleRep.card_simpleClass_of_blocks
#print axioms CatLib.QuasiBialgebra.IsQuasiHopf.finrank_le_of_rank_le
#print axioms CatLib.QuasiBialgebra.exists_bound_of_blocks
#print axioms CatLib.FiniteQuasiHopfAlgebra.finite_semisimple_rank_classes
#print axioms finite_semisimple_rank_classes
