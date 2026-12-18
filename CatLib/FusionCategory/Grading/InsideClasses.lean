/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:36:35 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TannakianClasses
public import CatLib.FusionCategory.Grading.NilpotentTower

/-! # Viewing a fusion subcategory of a subcategory in the original category -/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [BraidedFusionCategory k C]
  [Fintype (SimpleClass C)]
local notation "Sub" => ClosedSimpleClasses k C

open FusionCenter
attribute [local instance] fusionCategory
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

local instance subBraided (S : ClosedSimpleClasses k C) : BraidedFusionCategory k S.Category :=
  BraidedFusionCategory.ofExisting k _

variable (S : ClosedSimpleClasses k C) [Fintype (SimpleClass S.Category)]
  (T : ClosedSimpleClasses k S.Category)

def inside : Sub :=
  FusionImage.classes (C := T.Category) k (T.property.ι ⋙ S.property.ι)
    (T.property.fullyFaithfulι.comp S.property.fullyFaithfulι)

theorem inside_iff (X : S.Category) :
    (S.inside T).property X.obj ↔ T.property X := by
  rw [inside,FusionImage.property]
  constructor
  · rintro ⟨Y,⟨e⟩⟩
    exact T.property.prop_of_iso (S.property.isoMk e : Y.obj ≅ X) Y.property
  · exact fun h => ⟨⟨X,h⟩,⟨Iso.refl _⟩⟩

theorem inside_le (K : Sub) :
    S.inside T ≤ K ↔ ∀ X : S.Category, T.property X → K.property X.obj := by
  rw [← property_le_iff]
  constructor
  · exact fun h X hx => h _ ((S.inside_iff T X).mpr hx)
  intro h X hx
  rw [inside,FusionImage.property] at hx
  obtain ⟨Y,⟨e⟩⟩ := hx
  exact K.property.prop_of_iso e (h Y.obj Y.property)

theorem inside_self : S.inside T ≤ S := (S.inside_le T S).mpr fun X _ => X.property

theorem inside_fpDim : (S.inside T).fpDim = T.fpDim := by
  let := SimpleClass.fintype k T.Category
  exact FusionImage.fpDim k _ _

theorem inside_eq_self (h : ∀ X : S.Category, T.property X) : S.inside T = S := by
  refine le_antisymm (S.inside_self T) ((property_le_iff ..).mp ?_)
  intro X hx
  exact (S.inside_iff T ⟨X,hx⟩).mpr (h _)

theorem inside_tannakian [CharZero k]
    (h : T.Tannakian) : (S.inside T).Tannakian := by
  let := T.inheritedSymmetry h.1
  let := SymmetricFusionCategory.ofExisting k T.Category
  let j : LinearBraidedEmbedding k T.Category C :=
    { F := T.property.ι ⋙ S.property.ι
      ff := T.property.fullyFaithfulι.comp S.property.fullyFaithfulι }
  exact tannakian_image j ((T.tannakian_iff h.1).mp h)

theorem inside_universal :
    S.inside (fusionUniversalGrading k S.Category).neutralClasses ≤ S.adjoint := by
  apply (S.inside_le ..).mpr
  intro X hx
  rw [property_adjoint]
  apply S.underlying_mem_adjoint
  rw [← fusionUniversalGrading_neutral k S.Category]
  exact hx

end CatLib.ClosedSimpleClasses
