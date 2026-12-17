/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:21:51 +08:00
-/
import CatLib.FusionCategory.Grading.BimoduleNeutral

open CatLib CategoryTheory MonoidalCategory
open scoped Classical
noncomputable section
attribute [local instance] FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false

variable {k C G : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] [Group G] (γ : FusionGrading k C G)
    (A : Mon (γ.Component 1))

-- No indecomposability or semisimplicity assumptions on the ambient
-- algebra are needed for a connected separable algebra of the neutral block.
example (sep : IsSeparableAlgebraObject A.X)
    (connected : Module.finrank k (𝟙_ (γ.Component 1) ⟶ A.X) = 1)
    (faithful : γ.IsFaithful) :
    letI := connectedBimoduleFusion k A sep connected
    Nonempty (MoritaDualEquivalence (C := γ.Component 1) (D := Bimod A A)
      k (RightModules A.X)) :=
  (γ.exists_connected_bimodule_extension A sep connected faithful).1

#print axioms Bimodule.mapFullyFaithful
#print axioms Bimodule.mapRestrictIso
#print axioms Bimodule.subcategoryEquivalence
#print axioms Bimodule.subcategoryEquivalenceMonoidal
#print axioms bimoduleForgetLinear
#print axioms connectedBimoduleFusion
#print axioms FusionGrading.exists_bimodule_extension
#print axioms FusionGrading.exists_connected_bimodule_extension
