/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:50:50 +08:00
-/
import CatLib.Models.FiniteGroupRepresentations.TwistClassification

/-! Both directions of EGNO 7.12.24, with the source group fixed. -/

open CategoryTheory CatLib CatLib.FiniteGroupRepresentations
open scoped MonoidAlgebra

universe u
variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Finite G]

noncomputable example : BialgebraTwist.Classes k k[G] ≃ ProjectiveRep.Pair.Classes k G :=
  twistPairClassification k G

example (J : BialgebraTwist k k[G]) (B : ProjectiveRep.Pair k G) :
    twistPairClassification k G ⟦J⟧ = B.classOf ↔
      Nonempty (ModuleEquivalence (FDRep k G) (twistFiber k G J).Vec (ProjectiveRep B.ψ)) :=
  twistPairClassification_eq_iff k G J B

example (B : ProjectiveRep.Pair k G) (J : BialgebraTwist k k[G]) :
    (twistPairClassification k G).symm B.classOf = ⟦J⟧ ↔
      RealizesPair (twistFiber k G J) B :=
  twistPairClassification_symm_eq_iff k G B J

#print axioms exists_pair
#print axioms exists_fiber_of_pair
#print axioms RealizesPair.unique
#print axioms RealizesPair.of_eq
#print axioms RealizesPair.unique_fiber
#print axioms RealizesPair.of_iso
#print axioms fiberPairClassification
#print axioms twistPairClassification
#print axioms twistPairClassification_eq_iff
#print axioms twistPairClassification_symm_eq_iff
