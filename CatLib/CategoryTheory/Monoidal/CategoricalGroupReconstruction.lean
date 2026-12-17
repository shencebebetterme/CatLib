/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:01:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CategoricalGroupAssociator

/-! # Reconstruction of categorical groups from their associators (EGNO 2.11.5)

First identify a skeletal category with the model by recording the coefficient
of each arrow. The tensor comparison has scalar one. Its unit comparison
accounts for the original unitor at the unit. For an arbitrary category we
apply the construction to Mathlib's monoidal skeleton.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsCategoricalGroup
open CategoryTheory MonoidalCategory
universe u v
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (h : IsCategoricalGroup C) (s : Skeletal C)

set_option backward.isDefEq.respectTransparency false

/-- The object is its own degree, and each morphism is encoded by its scalar. -/
def toModel : C ⥤ (h.presentation s).Model where
  obj X := ⟨X⟩
  map f := ⟨CategoricalGroupModel.ext (h.obj_eq s f), h.scalar s f⟩
  map_id X := CategoricalGroupModel.Hom.ext (h.scalar_id s X)
  map_comp f g := CategoricalGroupModel.Hom.ext (h.scalar_comp s f g)

instance toModel_faithful : (h.toModel s).Faithful where
  map_injective e := h.scalar_injective s (congrArg CategoricalGroupModel.Hom.scalar e)

instance toModel_full : (h.toModel s).Full where
  map_surjective f := by
    have p := congrArg CategoricalGroupModel.degree f.eq
    exact ⟨h.homEquiv p f.scalar, CategoricalGroupModel.Hom.ext (h.scalar_homEquiv s p f.scalar)⟩

instance toModel_essSurj : (h.toModel s).EssSurj where
  mem_essImage X := ⟨X.degree, ⟨Iso.refl X⟩⟩

instance toModel_isEquivalence : (h.toModel s).IsEquivalence where

/-- The scalar triangle supplies the two unit axioms. No change of the
associator by a normalizing cochain is needed. -/
def toModelCoreMonoidal : (h.toModel s).CoreMonoidal where
  εIso := CategoricalGroupModel.scalarIso rfl (h.unitScalar s)⁻¹
  μIso X Y := Iso.refl _
  μIso_hom_natural_left f X := by
    apply CategoricalGroupModel.Hom.ext
    change h.scalar s f * 1 = 1 * h.scalar s (f ▷ X)
    rw [scalar_whiskerRight, mul_one, one_mul]
  μIso_hom_natural_right X f := by
    apply CategoricalGroupModel.Hom.ext
    change h.action X (h.scalar s f) * 1 = 1 * h.scalar s (X ◁ f)
    rw [scalar_whiskerLeft, mul_one, one_mul]
  associativity X Y Z := by
    apply CategoricalGroupModel.Hom.ext
    change 1 * (1 * h.associatorScalar s X Y Z) =
      h.associatorScalar s X Y Z * (h.action X 1 * 1)
    rw [map_one, one_mul, one_mul, one_mul, mul_one]
  left_unitality X := by
    apply CategoricalGroupModel.Hom.ext
    change (h.associatorScalar s (𝟙_ C) (𝟙_ C) X)⁻¹ =
      (h.unitScalar s)⁻¹ * (1 * h.scalar s (λ_ X).hom)
    rw [one_mul, model_leftUnitor]
  right_unitality X := by
    apply CategoricalGroupModel.Hom.ext
    change h.associatorScalar s X (𝟙_ C) (𝟙_ C) =
      h.action X ((h.unitScalar s)⁻¹) * (1 * h.scalar s (ρ_ X).hom)
    rw [one_mul, model_rightUnitor]

instance toModel_monoidal : (h.toModel s).Monoidal := (h.toModelCoreMonoidal s).toMonoidal

/-- An explicit monoidal equivalence for a skeletal categorical group. -/
theorem equivalent_model : MonoidallyEquivalent C (h.presentation s).Model :=
  ⟨(h.toModel s).asEquivalence, ⟨h.toModel_monoidal s⟩⟩

/-- The presentation does not require a skeletal hypothesis on the input category. -/
def skeletonPresentation : CategoricalGroupPresentation.{u,v} :=
  h.skeleton.presentation (skeleton_skeletal C)

/-- The monoidal skeleton followed by the coefficient functor. -/
theorem reconstruction : MonoidallyEquivalent C h.skeletonPresentation.Model := by
  have e : MonoidallyEquivalent C (Skeleton C) :=
    ⟨(skeletonEquivalence C).symm, ⟨inferInstanceAs (skeletonEquivalence C).inverse.Monoidal⟩⟩
  exact e.trans (h.skeleton.equivalent_model (skeleton_skeletal C))

include h in
/-- EGNO 2.11.5, existence of a skeletal presentation. -/
theorem exists_presentation :
    ∃ P : CategoricalGroupPresentation.{u,v}, MonoidallyEquivalent C P.Model :=
  ⟨h.skeletonPresentation, h.reconstruction⟩

end CatLib.IsCategoricalGroup
