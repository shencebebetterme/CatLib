/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:33:18 +08:00
-/
import CatLib.FusionCategory.Grading.GradedClasses

/-! The classification permits different ambient and neutral fusion categories. -/

noncomputable section
open CategoryTheory CatLib CatLib.FusionGrading
open scoped Classical
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {B C D : Type (u+1)} [Category.{u} B] [Category.{u} C] [Category.{u} D]
    [FusionCategory k B] [FusionCategory k C] [FusionCategory k D]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass D)]

example : FusionGrading.Classes k G ≃ BrauerPicardClasses k G :=
  brauerPicardClassification k G

example (γ : FusionGrading k C G) (hγ : γ.IsFaithful) :
    brauerPicardClassification k G (Quotient.mk _ (γ.model hγ)) =
      Quotient.mk _ (γ.model hγ).extract := rfl

example (γ : FusionGrading k C G) (δ : FusionGrading k D G)
    (hγ : γ.IsFaithful) (hδ : δ.IsFaithful) :
    Nonempty ((γ.model hγ).extract.system.Comparison (δ.model hδ).extract.system) ↔
      Nonempty (γ.GradedEquivalence δ) :=
  (γ.model hγ).extract_iff (δ.model hδ)

example {c : G → InvertibleBimoduleClass.{u+1,u} k B B}
    (X : InvertibleBimoduleClass.Extension c) :
    (brauerPicardClassification k G).symm (Quotient.mk _ X.data) =
      Quotient.mk _ (X.system.grading.model X.system.faithful) := rfl

example (X Y : BrauerPicardData k G) :
    X.classOf = Y.classOf ↔ Nonempty (X.system.Comparison Y.system) :=
  X.classOf_eq_iff Y

#print axioms CatLib.FusionGrading.Model.reconstruction
#print axioms CatLib.FusionGrading.Model.extract_iff
#print axioms CatLib.FusionGrading.BrauerPicardData.extract_realize
#print axioms CatLib.FusionGrading.brauerPicardClassification
