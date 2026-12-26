/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.ThickMonoidal
public import CatLib.FusionCategory.Subcategory

@[expose] public section
open CatLib
/-! # Fusion subcategories are the thick monoidal classes of a fusion category -/

namespace CatLib.TensorCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Fusion

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [AdmitsFusion k C]

/-- A fusion subcategory of a fusion category is a thick monoidal class of objects. -/
theorem IsFusionSubcategory.isThickMonoidal (P : ObjectProperty C) [h : IsFusionSubcategory k P] :
    IsThickMonoidal P :=
  { h.toIsMonoidal, h.toIsStableUnderRetracts with prop_biprod := h.prop_biprod }

/-- A thick monoidal class of objects of a fusion category is a fusion subcategory. -/
theorem IsThickMonoidal.isFusionSubcategory (P : ObjectProperty C) [h : IsThickMonoidal P] :
    IsFusionSubcategory k P :=
  { h.toIsMonoidal, h.toIsStableUnderRetracts with prop_biprod := h.prop_biprod }

/-- In a fusion category the fusion subcategories are the thick monoidal classes of
objects. -/
theorem isFusionSubcategory_iff_isThickMonoidal (P : ObjectProperty C) :
    IsFusionSubcategory k P ↔ IsThickMonoidal P :=
  ⟨fun _ => IsFusionSubcategory.isThickMonoidal k P,
    fun _ => IsThickMonoidal.isFusionSubcategory k P⟩

end Fusion

end CatLib.TensorCategory
