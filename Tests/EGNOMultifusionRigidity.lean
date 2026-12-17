/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:48:04 +08:00
-/
import CatLib.FusionCategory.Center.MultifusionMaschke
import CatLib.FusionCategory.Finiteness.MultifusionTargets
import CatLib.FusionCategory.Deformation.ModuleAction

open CategoryTheory CatLib CatLib.DavydovYetter

universe u v
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (C D : Type*) [Category* C] [Category* D] [MultifusionCategory k C] [MultifusionCategory k D]

example (Z : Center C) : Injective Z := FusionCenter.injective_of_multifusion k Z

example (F : C ⥤ D) [F.Linear k] [F.Additive] [F.Monoidal] :
    Subsingleton (H2 F k) := subsingleton_H2 k F

example {J : Type*} (F : J → C ⥤ D) [∀ j, (F j).Additive] [∀ j, (F j).Monoidal] [∀ j, (F j).Linear k] :
    ∃ s : Finset J, ∀ j, ∃ i ∈ s, ∃ e : F j ≅ F i, e.hom.IsMonoidal :=
  finite_tensorFunctors_to_multifusion k F

example : Finite (Quotient (SemisimpleModuleModel.moduleSetoid.{v} k C)) :=
  SemisimpleModuleModel.finite_classes k C

#check FusionCenter.inductionUnit_pairedTrace
#check DavydovYetter.tensor_formal_rigidity
#check LinearAction.action_formal_rigidity
#check SemisimpleModuleModel.finite_family_of_fixed_rank

#print axioms FusionCenter.injective_of_multifusion
#print axioms DavydovYetter.tensor_formal_rigidity
#print axioms finite_tensorFunctors_to_multifusion
#print axioms LinearAction.action_formal_rigidity
#print axioms SemisimpleModuleModel.finite_family_of_fixed_rank
#print axioms SemisimpleModuleModel.finite_classes