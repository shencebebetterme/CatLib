/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:50:37 +08:00
-/
import CatLib.FusionCategory.Grading.FixedExtension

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

/-- The normalized representative uses only bimodules over B. -/
example : ∃ Z : FixedExtension k G B,
    fixedBrauerPicardClassification k G B M.classOf = Quotient.mk _ Z := by
  obtain ⟨Z,h⟩ := FixedExtension.exists_extract M
  refine ⟨Z,(fixedBrauerPicardClassification k G B).symm.injective ?_⟩
  rw [Equiv.symm_apply_apply,fixedBrauerPicardClassification_symm_mk]
  exact h.symm

example (c d : G → InvertibleBimoduleClass.{u+1,u} k B B)
    (P : InvertibleBimoduleClass.Extension c) (Q : InvertibleBimoduleClass.Extension d) :
    (FixedExtension.realize (k := k) (G := G) (B := B) ⟨c,P⟩).classOf =
      (FixedExtension.realize (k := k) (G := G) (B := B) ⟨d,Q⟩).classOf ↔
    ∃ p : P.system.Comparison Q.system,
      MonoidallyIsomorphic (P.neutralFunctor ⋙ p.equiv.functor) Q.neutralFunctor :=
  FixedExtension.realize_eq_iff _ _

#print axioms RestrictAction.relativeProduct
#print axioms PicardMultiplication.Rebase.exists_marked
#print axioms PicardMultiplication.Rebase.marked
#print axioms FixedExtension.normalize
#print axioms fixedBrauerPicardClassification
