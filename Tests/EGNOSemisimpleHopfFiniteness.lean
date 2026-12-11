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
