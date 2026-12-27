/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:46:16 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ExtensionClassification

@[expose] public section

/-! # Geometric classification, with the group in the universe of spaces -/

open CategoryTheory CatLib CatLib.FusionGrading
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {G : Type (u+2)} [Group G] [Finite G]

example : MarkedModel.Classes k G B ≃
    PointedHomotopyClasses (nerveClassifyingSpace G) (BrauerPicard.space k B) :=
  extensionClassification k G B

example (M N : MarkedModel k G B)
    (c : PointedHomotopyClasses (nerveClassifyingSpace G) (BrauerPicard.space k B))
    (hm : M.IsClassifyingClass c) (hn : N.IsClassifyingClass c) :
    ∃ e : M.model.grading.GradedEquivalence N.model.grading,
      ∃ i : M.marking.functor ⋙ e.equiv.functor ≅ N.marking.functor, i.hom.IsMonoidal :=
  (M.classOf_eq_iff N).mp ((extensionClassification k G B).injective
    (((M.extensionClassification_eq_iff c).mpr hm).trans
      ((N.extensionClassification_eq_iff c).mpr hn).symm))

example (H : Type u) [Group H] [Finite H] :
    MarkedModel.Classes k H B ≃
      PointedHomotopyClasses (nerveClassifyingSpace (ULift.{u+2} H)) (BrauerPicard.space k B) :=
  pointedBrauerPicardClassification k B MulEquiv.ulift

#print axioms CatLib.FusionGrading.extensionClassification
#print axioms CatLib.FusionGrading.MarkedModel.existsUnique_classifyingClass
#print axioms CatLib.FusionGrading.MarkedModel.extensionClassification_eq_iff
#print axioms CatLib.FusionGrading.FixedExtension.equivalent_iff_cylinder
