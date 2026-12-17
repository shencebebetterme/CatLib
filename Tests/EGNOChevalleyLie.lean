/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:44:29 +08:00
-/
import CatLib.RepresentationTheory.NormalizedLieAction
import CatLib.RepresentationTheory.ChevalleyLieDescent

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

example [IsIrreducible k L V] [IsIrreducible k L W] :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) :=
  RepresentationTheory.chevalley_lie k L V W

example [ComplementedLattice (LieSubmodule k L V)] [ComplementedLattice (LieSubmodule k L W)] :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) :=
  RepresentationTheory.chevalley_lie_of_semisimple k L V W

#print axioms LieTheory.exists_trace_complement
#print axioms LieTheory.exists_equivariant_of_nontrivial_action
#print axioms LieTheory.weyl_complete_reducibility
#print axioms RepresentationTheory.chevalley_lie_of_triangularizable
#print axioms LieTheory.completelyReducible_baseChange_of_simple
#print axioms LieTheory.completelyReducible_baseChange
#print axioms LieTheory.completelyReducible_of_baseChange
#print axioms RepresentationTheory.chevalley_lie_of_semisimple
#print axioms RepresentationTheory.chevalley_lie

example {F G S U : Type*} [Field F] [Group G] [LieRing S] [AddCommGroup U]
    [Module F U] [FiniteDimensional F U] [LieRingModule S U]
    (ρ : Representation F G U) [ρ.IsIrreducible]
    (normal : ∀ g : G, ∀ x : S, ∃ y : S, ∀ v : U, ρ g ⁅x,v⁆ = ⁅y,ρ g v⁆) :
    ComplementedLattice (LieSubmodule F S U) :=
  RepresentationTheory.semisimple_of_normalized_action ρ normal

#print axioms RepresentationTheory.semisimple_of_normalized_action
