/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:58:50 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Coloured

/-! # Interpretation of coloured braids in an arbitrary braided category

Choose an expression only to evaluate an arrow. Joyal–Street coherence
makes the evaluation independent of that choice.
-/

@[expose] public section
noncomputable section
namespace CatLib.FreeBraided
open CategoryTheory MonoidalCategory BraidedCategory StringDiagram Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  (c : I → C) {A B D E : FreeBraided I} {a b : Boundary I}

/-- The value is the same for all structural representatives. -/
def value (f : A ⟶ B) : A.word.obj c ⟶ B.word.obj c :=
  ((generated f).choose.iso c).hom

theorem value_eq (f : A ⟶ B) (p : StructuralPath I A.word B.word) (h : ofPath p = f) :
    value c f = (p.iso c).hom :=
  StructuralPath.braided_coherence c _ p ((ofPath_eq _ _).mp ((generated f).choose_spec.trans h.symm))

theorem value_tensor (f : A ⟶ B) (g : D ⟶ E) :
    value c (f ⊗ₘ g) = value c f ⊗ₘ value c g := by
  obtain ⟨p, hp⟩ := generated f
  obtain ⟨q, hq⟩ := generated g
  rw [value_eq c f p hp, value_eq c g q hq]
  exact value_eq c _ (p.pair q) (by subst f; subst g; rfl)

/-- The functor defined by a choice of objects for the generators. -/
def interpret : FreeBraided I ⥤ C where
  obj A := A.word.obj c
  map f := value c f
  map_id A := value_eq c _ (.refl A.word) rfl
  map_comp f g := by
    obtain ⟨p, hp⟩ := generated f
    obtain ⟨q, hq⟩ := generated g
    rw [value_eq c f p hp, value_eq c g q hq]
    exact value_eq c _ (p.trans q) (by subst f; subst g; rfl)

theorem interpret_path (p : StructuralPath I a b) :
    (interpret c).map (ofPath p) = (p.iso c).hom := value_eq c _ p rfl

/-- Evaluation preserves the bracketed tensor product strictly. -/
def interpretCore : (interpret c).CoreMonoidal where
  μIso _ _ := Iso.refl _
  εIso := Iso.refl _
  μIso_hom_natural_left f X := by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change value c f ▷ X.word.obj c = value c (f ⊗ₘ 𝟙 X)
    rw [value_tensor, value_eq c (𝟙 X) (.refl X.word) rfl, StructuralPath.iso, Iso.refl_hom,
      tensorHom_id]
  μIso_hom_natural_right X f := by
    rw [Iso.refl_hom, Iso.refl_hom, Category.id_comp, Category.comp_id]
    change X.word.obj c ◁ value c f = value c (𝟙 X ⊗ₘ f)
    rw [value_tensor, value_eq c (𝟙 X) (.refl X.word) rfl, StructuralPath.iso, Iso.refl_hom,
      id_tensorHom]
  associativity A B D := by
    simp only [Iso.refl_hom, id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
    exact interpret_path c (.assoc A.word B.word D.word)
  left_unitality A := by
    simp only [Iso.refl_hom, id_whiskerRight, Category.id_comp]
    exact (interpret_path c (.left A.word)).symm
  right_unitality A := by
    simp only [Iso.refl_hom, whiskerLeft_id, Category.id_comp]
    have e : ofPath (StructuralPath.right A.word) = (ρ_ A).hom :=
      Subtype.ext (StructuralPath.iso_right _ _)
    exact (StructuralPath.iso_right c A.word).symm.trans (value_eq c _ _ e).symm

instance interpretMonoidal : (interpret c).Monoidal := (interpretCore c).toMonoidal

instance interpretBraided : (interpret c).Braided where
  braided A B := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]
    exact interpret_path c (.swap A.word B.word)

/-- Interpretation takes the generator of colour `i` to `c i` definitionally. -/
@[simp] theorem interpret_generator (i : I) : (interpret c).obj (generator i) = c i := rfl

end CatLib.FreeBraided
