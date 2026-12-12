import CatLib.RepresentationTheory.ChevalleyLie

open CatLib LieAlgebra LieModule
open scoped TensorProduct

variable (k L V W : Type*) [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V] [FiniteDimensional k V]
  [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W] [FiniteDimensional k W]

example [FiniteDimensional k L] [IsSemisimple k L] :
    ComplementedLattice (LieSubmodule k L V) := LieTheory.weyl_complete_reducibility k L V

example [IsAlgClosed k] [IsIrreducible k L V] [IsIrreducible k L W] :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) :=
  RepresentationTheory.chevalley_lie_of_triangularizable k L V W

#print axioms LieTheory.exists_trace_complement
#print axioms LieTheory.exists_equivariant_of_nontrivial_action
#print axioms LieTheory.weyl_complete_reducibility
#print axioms RepresentationTheory.chevalley_lie_of_triangularizable
