/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:50:37 +08:00
-/
import CatLib.FusionCategory.Grading.MarkedClasses

/-! # Classifying extensions of a fixed neutral category -/

noncomputable section
open CategoryTheory CatLib FusionGrading
open scoped Classical
universe u
variable (k G : Type u) [Field k] [Group G] [IsAlgClosed k] [Finite G]
    (B : Type (u+1)) [Category.{u} B] [FusionCategory k B]
    (M : MarkedModel k G B) (X Y : MarkedBrauerPicardData k G B)

example : MarkedModel.Classes k G B ≃ MarkedBrauerPicardData.Classes k G B :=
  markedBrauerPicardClassification k G B

example : ∃ Z : MarkedBrauerPicardData k G B, Z.data = M.model.extract ∧
    Z.realize.classOf = M.classOf :=
  MarkedBrauerPicardData.exists_extract M

example : ∃ Z : MarkedBrauerPicardData k G B, Z.data = M.model.extract ∧
    markedBrauerPicardClassification k G B M.classOf = Quotient.mk _ Z :=
  markedBrauerPicardClassification_mk k G B M

example : X.realize.classOf = Y.realize.classOf ↔
    ∃ p : X.data.system.Comparison Y.data.system,
      MonoidallyIsomorphic (X.neutral ⋙ p.equiv.functor) Y.neutral :=
  X.realize_eq_iff Y

example : (markedBrauerPicardClassification k G B).symm (Quotient.mk _ X) =
    X.realize.classOf := markedBrauerPicardClassification_symm_mk k G B X

#print axioms BrauerPicardData.baseInclusion_comp_image
#print axioms MarkedBrauerPicardData.realize
#print axioms MarkedBrauerPicardData.realize_eq_iff
#print axioms MarkedBrauerPicardData.exists_extract
#print axioms markedBrauerPicardClassification
#print axioms markedBrauerPicardClassification_mk
#print axioms markedBrauerPicardClassification_symm_mk
