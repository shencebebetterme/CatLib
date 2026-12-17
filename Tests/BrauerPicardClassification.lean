/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:32:48 +08:00
-/
import CatLib.FusionCategory.Grading.BrauerPicardClassification

/-! # Building and recovering faithful gradings -/

open CategoryTheory CatLib
open scoped Classical
noncomputable section
universe u
variable {k G : Type u} [Field k] [Group G]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {c : G → InvertibleBimoduleClass.{u+1,u} k B B}
    (X : InvertibleBimoduleClass.Extension c)

example : Nonempty (InvertibleBimoduleClass.Extension c) ↔
    ∃ P : PicardMultiplication k G B, P.classOf = c ∧
      ∃ w : P.HasReassociation, P.obstruction₄ w = 0 :=
  InvertibleBimoduleClass.Extension.nonempty_iff

variable [IsAlgClosed k] [Finite G]

example : FusionCategory k X.system.Total := inferInstance
example : X.system.grading.IsFaithful := X.system.faithful
example : X.marking.functor.Monoidal := inferInstance
example (g : G) : (X.products.piece g).carrier ≌ X.system.grading.Component g := X.component g

attribute [local instance] FusionGrading.neutralFusionCategory
variable [Fintype (SimpleClass B)] (γ : FusionGrading k B G) (hf : γ.IsFaithful)

example : (γ.brauerPicardExtension hf).system.grading.GradedEquivalence γ :=
  γ.brauerPicardReconstruction hf

#print axioms PicardMultiplication.obstruction₄_eq_zero_iff_coherent
#print axioms InvertibleBimoduleClass.Extension.nonempty_iff
#print axioms InvertibleBimoduleClass.Extension.system
#print axioms InvertibleBimoduleClass.Extension.marking
#print axioms InvertibleBimoduleClass.Extension.multiplicationIso
#print axioms InvertibleBimoduleClass.Extension.classification_over
#print axioms FusionGrading.brauerPicardExtension
#print axioms FusionGrading.brauerPicardReconstruction
