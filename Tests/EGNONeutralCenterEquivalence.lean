/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:36:48 +08:00
-/
import CatLib.FusionCategory.Grading.NeutralDescentEquivalence

noncomputable section
open CategoryTheory CatLib
open scoped Classical
universe u v w

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {C : Type w} [Category.{v} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful)

example :
    letI := γ.neutralDescentSource hf
    LinearBraidedEquivalence k (Deequivariantization.Modules γ.neutralRepresentation)
      (Center (γ.Component 1)) := γ.neutralCenterEquivalence hf

example :
    letI := γ.neutralDescentSource hf
    (γ.neutralCenterEquivalence hf).equiv.functor = γ.neutralDescent := rfl

#print axioms CatLib.FunctorMonadAction.augmentationAdjunction
#print axioms CatLib.RightModules.scalarExtensionMonoidal
#print axioms CatLib.RightModules.augmentedImageComparison
#print axioms CatLib.RightModules.augmentedExtensionBraided
#print axioms CatLib.FusionGrading.centralizerClasses_representationImage
#print axioms CatLib.FusionGrading.neutralDescentSource
#print axioms CatLib.FusionGrading.neutralDescentBraided
#print axioms CatLib.FusionGrading.neutralCenterEquivalence

