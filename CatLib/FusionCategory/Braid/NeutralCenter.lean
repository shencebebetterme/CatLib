/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:19:53 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BraidImage
public import CatLib.FusionCategory.Grading.NeutralRestriction
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification

/-! # Finite images for braids on neutral central objects -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory ArtinBraid
set_option backward.isDefEq.respectTransparency false

open scoped Classical
universe u
variable {k : Type} [Field k] [IsAlgClosed k] {C : Type u} [Category.{0} C]
  [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
attribute [local instance] neutralFusionCategory

/-- Restricting the half-braiding retains all morphism information. -/
theorem neutralRestriction_faithful : γ.neutralRestriction.Faithful where
  map_injective eq := γ.neutralCarriers.hom_ext (Center.ext _ _ (congrArg (fun t => t.f.hom) eq))

/-- The neutral component of a grading is pointed when all its simple
labels are invertible in the ambient category. -/
theorem pointed_neutral (pt : ∀ i : SimpleClass C, γ.degree i = 1 → IsTensorInvertible i.rep) :
    IsPointedTensorCategory (C := γ.Component 1) := by
  intro X hX
  let F := (γ.component k C 1).ι
  let := γ.simple_underlying X
  have inv : IsTensorInvertible X.obj := by
    apply IsTensorInvertible.of_iso _ (SimpleClass.repOfIso _)
    apply pt
    exact (γ.component_simple_rep _ _).mp ((γ.component k C 1).prop_of_iso
      (SimpleClass.repOfIso X.obj).symm X.property)
  apply (simple_invertible_iff_fpDim_sq_one k X).mpr
  rw [← fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
    (Functor.Monoidal.εIso F).symm]
  exact (simple_invertible_iff_fpDim_sq_one k X.obj).mp inv

/-- The degree-one part of the center inherits property F as soon as
the neutral component of the graded category is group-theoretical. -/
theorem neutral_center_propertyF (gt : IsGroupTheoreticalFusion k (γ.Component 1)) :
    PropertyF γ.neutralCarriers.FullSubcategory := by
  let := γ.neutralRestriction_faithful
  exact PropertyF.of_faithful γ.neutralRestriction gt.center_propertyF

/-- Naidu–Rowell, Theorem 1.1(iv), for all generalized Tambara–Yamagami
rules. The neutral central objects are those supported on invertibles. -/
theorem tambara_yamagami (h : HasGeneralizedTambaraYamagamiRules C) :
    ∃ δ : FusionGrading k C (Multiplicative (ZMod 2)), δ.IsFaithful ∧
      δ.neutralClasses = ClosedSimpleClasses.invertibles k C ∧
      PropertyF δ.neutralCarriers.FullSubcategory := by
  obtain ⟨δ,hδ,eq⟩ := h.parity_grading k
  refine ⟨δ,hδ,eq,δ.neutral_center_propertyF (groupTheoretical_of_pointed k _ ?_)⟩
  apply δ.pointed_neutral
  intro i hi
  change (ClosedSimpleClasses.invertibles k C).mem i
  rw [← eq]; exact hi

end CatLib.FusionGrading
