/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:34:37 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # The null extension maps to a coboundary in all positive degrees -/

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
local notation "P" => finiteRelative k (𝟭 (FiniteModuleRep k H))
local notation "U" => FiniteModuleRep.restrict k (QuantumDouble.ofAlgebra k H)
local notation "D₀" => CategoryTheory.Functor.obj (CategoryTheory.Equivalence.functor (DavydovYetter.Hopf.doubleEquivalence k H))

example (X W : RelativeCenter (𝟭 (FiniteModuleRep k H))) (n : ℕ) :
    DavydovYetter.Bar.classOf k (P) X W (n+1) (DavydovYetter.Hopf.pathCycle k H X W n
      (ExtensionPath.nullPath (U) (D₀ W) (D₀ X) n)) = 0 :=
  (DavydovYetter.Hopf.pathCycle_zero_iff k H X W n _).mpr (Relation.EqvGen.refl _)

#print axioms DavydovYetter.Hopf.resolution_word
#print axioms DavydovYetter.Hopf.gamma_basis
#print axioms DavydovYetter.Hopf.gamma_symm_basis
#print axioms DavydovYetter.Hopf.gamma_d
#print axioms DavydovYetter.Hopf.gamma_product
#print axioms DavydovYetter.Hopf.gammaIso
#print axioms DavydovYetter.Hopf.gammaClass_classOf
#print axioms DavydovYetter.Hopf.gammaClass_yoneda
#print axioms ExtensionPath.comparison_factorCycle
#print axioms ExtensionPath.eta_zero_iff
#print axioms DavydovYetter.Hopf.pathTensor_one
#print axioms DavydovYetter.Hopf.pathTensor_snoc
#print axioms DavydovYetter.Hopf.pathCycle_comparison
#print axioms DavydovYetter.Hopf.pathCycle_zero_iff
#print axioms DavydovYetter.Hopf.pathCycle_two_zero_iff
#print axioms DavydovYetter.Hopf.pathCycle_formula
#print axioms DavydovYetter.Hopf.exists_pathCycle
