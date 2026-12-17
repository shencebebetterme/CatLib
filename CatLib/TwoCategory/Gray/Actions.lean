/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:22:42 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Monoid

/-! # Strict partial tensor functors in a Gray monoid

Each restriction of the tensor to a single variable has identity
compositors by cubicality. We package them as strict 2-functors, keeping
the original pseudofunctorial data definitionally unchanged.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false

namespace IsIdentity

/-- Identity comparisons compose. -/
theorem trans {C : Type*} [Category* C] {X Y Z : C} {i : X ≅ Y} {j : Y ≅ Z}
    (h : IsIdentity i) (k : IsIdentity j) : IsIdentity (i ≪≫ j) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := k
  exact ⟨rfl, Iso.ext (Category.id_comp _)⟩

/-- Products of identity comparisons are identity comparisons. -/
theorem prod {C D : Type*} [Category* C] [Category* D] {X Y : C} {U V : D}
    {i : X ≅ Y} {j : U ≅ V} (h : IsIdentity i) (k : IsIdentity j) :
    IsIdentity (i.prod j) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := k
  exact ⟨rfl, rfl⟩

/-- A pseudofunctor preserves identity 2-cells. -/
theorem map {A B : Type*} [Bicategory A] [Bicategory B] {X Y : A} {f g : X ⟶ Y}
    {i : f ≅ g} (h : IsIdentity i) (F : A ⥤ᵖ B) : IsIdentity (F.map₂Iso i) := by
  obtain ⟨p, rfl⟩ := h
  exact ⟨congrArg F.map p, F.map₂Iso_eqToIso _ _ _⟩

end IsIdentity

/-- Bundle a pseudofunctor whose given comparisons are identities
as a strict pseudofunctor, without replacing those comparisons. -/
def asStrict {A B : Type*} [Bicategory A] [Bicategory B] (F : A ⥤ᵖ B)
    (h : ∀ X, IsIdentity (F.mapId X))
    (k : ∀ {X Y Z : A} (f : X ⟶ Y) (g : Y ⟶ Z), IsIdentity (F.mapComp f g)) :
    StrictPseudofunctor A B where
  toPseudofunctor := F
  map_id X := (h X).choose
  mapId_eq_eqToIso X := (h X).choose_spec
  map_comp f g := (k f g).choose
  mapComp_eq_eqToIso f g := (k f g).choose_spec

namespace MonoidStructure
open Bicategory.Prod
variable {B : Type*} [Bicategory B] [Strict B] (G : MonoidStructure B)

/-- Tensoring on the left by a fixed object is a strict 2-functor. -/
def tensoringLeft (X : B) : StrictPseudofunctor B B := by
  let S := sectR X B
  refine asStrict (S.toPseudofunctor.comp G.tensor) (fun Y => ?_) (fun {Y Z W} f g => ?_)
  · have h : IsIdentity (S.mapId Y) := ⟨_, S.mapId_eq_eqToIso Y⟩
    exact (h.map G.tensor).trans (G.cubical.normal _)
  · have h : IsIdentity (ρ_ (𝟙 X)).symm := by
      rw [Strict.rightUnitor_eqToIso]
      exact ⟨(Strict.comp_id _).symm, rfl⟩
    have k : IsIdentity (S.mapComp f g) :=
      h.prod (show IsIdentity (Iso.refl (f ≫ g)) from ⟨rfl, rfl⟩)
    exact (k.map G.tensor).trans (G.cubical.fst f (𝟙 X) g)

/-- Tensoring on the right by a fixed object is a strict 2-functor. -/
def tensoringRight (X : B) : StrictPseudofunctor B B := by
  let S := sectL B X
  refine asStrict (S.toPseudofunctor.comp G.tensor) (fun Y => ?_) (fun {Y Z W} f g => ?_)
  · have h : IsIdentity (S.mapId Y) := ⟨_, S.mapId_eq_eqToIso Y⟩
    exact (h.map G.tensor).trans (G.cubical.normal _)
  · have h : IsIdentity (λ_ (𝟙 X)).symm := by
      rw [Strict.leftUnitor_eqToIso]
      exact ⟨(Strict.id_comp _).symm, rfl⟩
    have k : IsIdentity (S.mapComp f g) :=
      IsIdentity.prod (show IsIdentity (Iso.refl (f ≫ g)) from ⟨rfl, rfl⟩) h
    exact (k.map G.tensor).trans (G.cubical.snd f (𝟙 X) g)

end MonoidStructure
end CatLib.TwoCategory.Gray
