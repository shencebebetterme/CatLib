/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:47:25 +08:00
-/
import CatLib.FusionCategory.Finiteness.Pointed
import CatLib.FusionCategory.Finiteness.PointedFunctors

/-! # Finite lists up to tensor equivalence and monoidal natural isomorphism -/

open CategoryTheory CatLib
universe u
variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Finite G]

example : Finite (groupCohomology (trivialAssociatorCoefficients G kˣ) 3) :=
  finite_associator_cohomology G k

example (C : Type*) [Category.{u} C] [PointedFusionCategory k C]
    (label : G ≃* (Skeleton C)ˣ) :
    ∃ (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
      (E : TwistedGradedVec.ofClass ξ ≌ C), E.functor.Linear k ∧ Nonempty E.functor.Monoidal :=
  PointedFusionCategory.exists_ofClass k G label

example {C D A : Type*} [Category* C] [Category* D] [PointedFusionCategory k C]
    [FusionCategory k D] (T : A → C ⥤ D)
    [∀ a, (T a).Additive] [∀ a, (T a).Monoidal] [∀ a, (T a).Linear k]
    (h : ∀ a b, ∀ e : T a ≅ T b, e.hom.IsMonoidal → a = b) : Finite A :=
  finite_of_pairwise_tensorFunctors_of_pointed k T h

#print axioms IsFiniteSemisimple.isoOfHomDimensions
#print axioms finite_underlying_tensorFunctors
#print axioms IsAssociatorCocycle.exists_torsion_representative
#print axioms finite_associator_cohomology
#print axioms finite_pointed_categorifications
#print axioms TensorDefect.cocycle
#print axioms isMonoidal_of_simple_pairs
#print axioms exists_torsion_tensorDefect
#print axioms finite_tensorFunctors_of_pointed
#print axioms finite_of_pairwise_tensorFunctors_of_pointed
