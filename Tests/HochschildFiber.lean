/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:32:15 +08:00
-/
import papers.P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology.Main

/-! # The cochain inclusion for the forgetful functor -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open scoped CatLib.FiniteVectorSpaces
open FiniteModuleRep
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
universe u
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

local notation "J" => 𝟙_ (RelativeCenter (𝟭 (FiniteModuleRep k H)))

example (n : ℕ) (x y : DavydovYetter.Bar.term k (J) (J) n)
    (e : (DavydovYetter.Hopf.forgetCochains k H).f n x = (DavydovYetter.Hopf.forgetCochains k H).f n y) : x = y :=
  DavydovYetter.Hopf.forgetCochains_injective k H n e

#print axioms DavydovYetter.Bar.pushAdjunction
#print axioms DavydovYetter.Bar.interchange
#print axioms DavydovYetter.Bar.adjunctionIso
#print axioms DavydovYetter.Bar.coregularIso
#print axioms DavydovYetter.Bar.finiteCoregularIso
#print axioms DavydovYetter.Hopf.coregular_counit
#print axioms DavydovYetter.Hopf.coaction_convolution
#print axioms DavydovYetter.Hopf.betaCoregular_apply
#print axioms DavydovYetter.Hopf.coregularBarIso
#print axioms DavydovYetter.Hopf.coregularIso
#print axioms FiniteModuleRep.freeCochain_d
#print axioms FiniteModuleRep.barHochschildIso
#print axioms DavydovYetter.Hopf.hochschildModuleIso
#print axioms DavydovYetter.Hopf.hochschildDYIso
#print axioms DavydovYetter.Hopf.coregularDYIso
#print axioms FiniteModuleRep.cofreeAdjunction_apply
#print axioms DavydovYetter.Hopf.hochschildReducedIso
#print axioms DavydovYetter.Hopf.coregular_d_apply
#print axioms DavydovYetter.Bar.coregularInclusion_apply
#print axioms DavydovYetter.Bar.fiberInclusion_injective
#print axioms DavydovYetter.Hopf.inclusion_apply
#print axioms DavydovYetter.Hopf.forgetCochains_injective
#print axioms DavydovYetter.Hopf.forgetCohomology
#print axioms AugmentedScalars.hom_exact
