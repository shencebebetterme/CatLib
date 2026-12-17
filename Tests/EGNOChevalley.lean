/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:37:44 +08:00
-/
import CatLib.RepresentationTheory.Chevalley

/-! Specializations of the complete reducibility results for EGNO 4.12.1. -/

open CatLib.RepresentationTheory
open scoped TensorProduct

section Groups

variable {k G V W : Type*} [Field k] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

example [Group G] [CharZero k] (ρ : Representation k G V) (σ : Representation k G W)
    (hρ : (Set.range ρ).Finite) (hσ : (Set.range σ).Finite) :
    (ρ.tprod σ).IsSemisimpleRepresentation :=
  chevalley_group_of_finite_image ρ σ hρ hσ

-- The abelian group can be infinite, with neither image finite.
example [CommGroup G] [IsAlgClosed k] [FiniteDimensional k V] [FiniteDimensional k W]
    (ρ : Representation k G V) (σ : Representation k G W)
    [ρ.IsIrreducible] [σ.IsIrreducible] : (ρ.tprod σ).IsSemisimpleRepresentation :=
  chevalley_group_of_commute ρ σ (fun g h => (Commute.all g h).map ρ)
    (fun g h => (Commute.all g h).map σ)

end Groups

-- The triangularizability hypotheses follow from algebraic closedness.
example (k L V W : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    [LieRing L] [LieAlgebra k L] [LieAlgebra.IsSolvable L]
    [AddCommGroup V] [Module k V] [LieRingModule L V] [LieModule k L V]
    [Module.Finite k V] [LieModule.IsIrreducible k L V]
    [AddCommGroup W] [Module k W] [LieRingModule L W] [LieModule k L W]
    [Module.Finite k W] [LieModule.IsIrreducible k L W] :
    ComplementedLattice (LieSubmodule k L (V ⊗[k] W)) :=
  chevalley_lie_of_solvable k L V W

#print axioms CatLib.RepresentationTheory.apply_mem_of_mem_span
#print axioms CatLib.RepresentationTheory.subrepresentationEquivOfSpanEq
#print axioms CatLib.RepresentationTheory.semisimple_iff_of_span_eq
#print axioms CatLib.RepresentationTheory.semisimple_of_finite_image
#print axioms CatLib.RepresentationTheory.chevalley_group_of_finite_image
#print axioms CatLib.RepresentationTheory.scalar_action_of_commute
#print axioms CatLib.RepresentationTheory.chevalley_group_of_commute
#print axioms CatLib.RepresentationTheory.chevalley_group_of_unitary
#print axioms CatLib.RepresentationTheory.scalar_action_of_solvable_ideal
#print axioms CatLib.RepresentationTheory.tensor_scalar_action_of_solvable_ideal
#print axioms CatLib.RepresentationTheory.lieTensorSubmoduleEquiv
#print axioms CatLib.RepresentationTheory.scalar_action_of_solvable
#print axioms CatLib.RepresentationTheory.chevalley_lie_of_solvable
