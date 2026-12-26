/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:34:37 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # Detection of degree-one classes on the forgetful functor -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open FiniteModuleRep HopfDouble
open scoped CatLib.FiniteVectorSpaces
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "Z" => RelativeCenter (𝟭 (FiniteModuleRep k H))
local notation "P" => finiteRelative k (𝟭 (FiniteModuleRep k H))

example (x : (DavydovYetter.Bar.complex k (P) (𝟙_ (Z)) (𝟙_ (Z))).homology 1) :
    DavydovYetter.Hopf.forgetCohomology k H 1 x = 0 ↔ x = 0 :=
  map_eq_zero_iff _ (DavydovYetter.Hopf.forgetCohomology_one_injective k H)

#print axioms DavydovYetter.Hopf.coaction
#print axioms DavydovYetter.Hopf.comm_iff
#print axioms DavydovYetter.Hopf.equivalence_isMonoidal
#print axioms FiniteRightComodule.representationEquivalence_isMonoidal
#print axioms DavydovYetter.Hopf.oppositeEquiv
#print axioms DavydovYetter.Hopf.reverse_comul
#print axioms DavydovYetter.Hopf.moduleEquivalence
#print axioms DavydovYetter.Hopf.moduleEquivalence_isMonoidal
#print axioms DavydovYetter.Hopf.module_action
#print axioms DavydovYetter.Hopf.extEquiv
#print axioms DavydovYetter.Hopf.extEquiv_yoneda
#print axioms DavydovYetter.Hopf.ofReverseBialgebra
#print axioms DavydovYetter.Hopf.doubleForget
#print axioms DavydovYetter.Hopf.double_f
#print axioms DavydovYetter.Hopf.doubleDualIso
#print axioms DavydovYetter.Hopf.doubleExtEquiv
#print axioms DavydovYetter.Hopf.doubleCoaction_basis
#print axioms DavydovYetter.Hopf.doubleSpace_mul
#print axioms DavydovYetter.Hopf.doubleCoalgebra
#print axioms FiniteModuleRep.adjoint_tmul
#print axioms FiniteModuleRep.adjoint_comm_iff
#print axioms DavydovYetter.Hopf.generatorEquiv
#print axioms DavydovYetter.Hopf.RegularTest.value_product
#print axioms DavydovYetter.Hopf.RegularTest.realize_d
#print axioms DavydovYetter.Bar.nested_read
#print axioms DavydovYetter.Hopf.psiIso
#print axioms DavydovYetter.Hopf.psiMap_d
#print axioms DavydovYetter.Hopf.psiMap_product
#print axioms DavydovYetter.Hopf.psiMap_apply
#print axioms DavydovYetter.Hopf.psi_symm
#print axioms FiniteModuleRep.IsConjugation.invariant_iff
#print axioms FiniteModuleRep.IsConjugation.centralizerEquiv
#print axioms FiniteModuleRep.IsConjugation.step
#print axioms DavydovYetter.Hopf.adjointCoordinates_action
#print axioms DavydovYetter.Hopf.centralizerEquiv_apply
#print axioms DavydovYetter.Hopf.powerDelta_apply
#print axioms DavydovYetter.Hopf.powerTail_tmul
#print axioms DavydovYetter.Hopf.centralizerEquiv_d
#print axioms DavydovYetter.Hopf.fiberTensors_d
#print axioms DavydovYetter.Hopf.centralizerIso
#print axioms DavydovYetter.Hopf.cartierIso
#print axioms DavydovYetter.Hopf.cartierComparison
#print axioms DavydovYetter.Hopf.forgetCohomology_one_injective
