/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:10:05 +08:00
-/
import CatLib.FusionCategory.Grading.NeutralDominance

open CatLib CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] {C : Type*} [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] (γ : FusionGrading k C G)

noncomputable example (h : γ.IsFaithful) : γ.representationFunctor.FullyFaithful :=
  γ.representationFullyFaithful h
noncomputable example : γ.representationFunctor.Braided := inferInstance
example : γ.representationFunctor.Linear k := inferInstance

example [Fintype G] (Z : Center C) :
    (∀ V : FDRep k G, Centralizes (γ.representationFunctor.obj V) Z) ↔
      γ.component k C 1 Z.1 := γ.centralizes_all_representations_iff Z

noncomputable example : γ.neutralRestriction.Braided := inferInstance

example : IsDominant γ.neutralRestriction := γ.neutralRestriction_dominant

#print axioms FusionGrading.neutralRestriction_dominant
#print axioms FusionGrading.neutral_induction
#print axioms FusionGrading.neutralRestrictionBraided
#print axioms FusionGrading.neutralRestrictionMonoidal
#print axioms FusionGrading.representationFullyFaithful
#print axioms FusionGrading.representationMonoidal
#print axioms FusionGrading.representationBraided
#print axioms FusionGrading.representationLinear
#print axioms FusionGrading.column_monodromy
#print axioms FusionGrading.centralizes_all_representations_iff

