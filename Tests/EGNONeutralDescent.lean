/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:23:43 +08:00
-/
import CatLib.FusionCategory.Grading.NeutralDescent
import CatLib.CategoryTheory.Monad.LinearExtension

noncomputable section
open CategoryTheory CatLib
universe u v w
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    {C : Type w} [Category.{v} C] [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)

example : IsDominant γ.neutralDescent := γ.neutralDescent_dominant
example : (rightModuleMonad (Deequivariantization.algebra γ.neutralRepresentation).X).free ⋙
    γ.neutralDescent ≅ γ.neutralRestriction := γ.neutralDescentFreeIso

#print axioms CatLib.FunctorMonadAction.extension
#print axioms CatLib.FunctorMonadAction.factorIso
#print axioms CatLib.RightModules.augmentedFreeIso
#print axioms CatLib.FusionGrading.neutralCharacter
#print axioms CatLib.FusionGrading.neutralDescentFreeIso
#print axioms CatLib.FusionGrading.neutralDescent_dominant

