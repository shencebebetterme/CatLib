/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:28:27 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center
public import CatLib.CategoryTheory.Monoidal.Centralizer.Tensor

/-! # Relative Drinfeld centers and Müger centralizers

A half-braiding relative to a strong monoidal functor is natural in objects
of its domain. For a fusion subcategory inclusion this is the category
`Z_D(C)` in EGNO, Theorem 8.21.5. The positive and negative braided
sections agree up to isomorphism precisely on objects centralizing the image.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib
variable {D C : Type*} [Category* D] [MonoidalCategory D] [Category* C] [MonoidalCategory C]
  (F : D ⥤ C) [F.Monoidal]

/-- A half-braiding with the image of a monoidal functor. -/
structure RelativeHalfBraiding (X : C) where
  /-- Move the object across each object in the functor's image. -/
  β (U : D) : X ⊗ F.obj U ≅ F.obj U ⊗ X
  naturality {U V : D} (f : U ⟶ V) :
    X ◁ F.map f ≫ (β V).hom = (β U).hom ≫ F.map f ▷ X
  monoidal (U V : D) :
    X ◁ (Functor.Monoidal.μIso F U V).hom ≫ (β (U ⊗ V)).hom =
      (α_ _ _ _).inv ≫ (β U).hom ▷ F.obj V ≫ (α_ _ _ _).hom ≫
        F.obj U ◁ (β V).hom ≫ (α_ _ _ _).inv ≫ (Functor.Monoidal.μIso F U V).hom ▷ X

/-- An object of the relative Drinfeld center is an object with a relative half-braiding. -/
def RelativeCenter := Σ X : C, RelativeHalfBraiding F X

namespace RelativeCenter
variable {F}

/-- Relative center morphisms intertwine the chosen crossings. -/
@[ext] structure Hom (X Y : RelativeCenter F) where
  f : X.1 ⟶ Y.1
  comm (U : D) : f ▷ F.obj U ≫ (Y.2.β U).hom = (X.2.β U).hom ≫ F.obj U ◁ f

attribute [reassoc] Hom.comm

instance : Category (RelativeCenter F) where
  Hom := Hom
  id X := ⟨𝟙 X.1, fun U => by simp⟩
  comp a b := ⟨a.f ≫ b.f, fun U => by
    rw [comp_whiskerRight, Category.assoc, b.comm, ← Category.assoc, a.comm,
      Category.assoc, whiskerLeft_comp]⟩

variable (F)
/-- Forget the relative half-braiding. -/
def forget : RelativeCenter F ⥤ C where
  obj X := X.1
  map f := f.f

instance : (forget F).Faithful where
  map_injective := fun h => Hom.ext h

/-- Restrict an ambient half-braiding to the image of the functor. -/
def restrict : Center C ⥤ RelativeCenter F where
  obj X := ⟨X.1, {
    β U := X.2.β (F.obj U)
    naturality f := X.2.naturality (F.map f)
    monoidal U V := by rw [X.2.naturality, X.2.monoidal]; simp only [Category.assoc] }⟩
  map f := ⟨f.f, fun U => f.comm (F.obj U)⟩

/-- For the identity functor, relative crossings are precisely ordinary half-braidings. -/
def equivIdentity (C : Type*) [Category* C] [MonoidalCategory C] :
    Center C ≌ RelativeCenter (𝟭 C) := by
  let G : RelativeCenter (𝟭 C) ⥤ Center C := {
    obj X := ⟨X.1, {
      β := X.2.β
      naturality := X.2.naturality
      monoidal U V := by simpa using X.2.monoidal U V }⟩
    map f := ⟨f.f, f.comm⟩ }
  exact CategoryTheory.Equivalence.mk (restrict (𝟭 C)) G
    (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      apply Center.ext
      change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
      simp))
    (NatIso.ofComponents (fun _ => Iso.refl _) (by
      intro X Y f
      apply Hom.ext
      change f.f ≫ 𝟙 _ = 𝟙 _ ≫ f.f
      simp))

variable [BraidedCategory C]

/-- Restrict the forward ambient braiding to obtain a section of the forgetful functor. -/
abbrev positive : C ⥤ RelativeCenter F := Center.ofBraided C ⋙ restrict F

/-- Restrict the inverse opposite crossings to obtain the other section. -/
abbrev negative : C ⥤ RelativeCenter F :=
  @Center.ofBraided C _ _ (reverseBraiding C) ⋙ restrict F

def fullyFaithfulPositive : (positive F).FullyFaithful where
  preimage a := a.f

def fullyFaithfulNegative : (negative F).FullyFaithful where
  preimage a := a.f

/-- If `X` centralizes the image, the identity of `X` identifies its two relative lifts. -/
def sectionIso (X : C) (h : ∀ U, Centralizes X (F.obj U)) :
    (positive F).obj X ≅ (negative F).obj X where
  hom := ⟨𝟙 X, fun U => by
    change 𝟙 X ▷ _ ≫ (β_ _ X).inv = (β_ X _).hom ≫ _ ◁ 𝟙 X
    simpa using ((centralizes_iff_braiding _ _).mp (h U)).symm⟩
  inv := ⟨𝟙 X, fun U => by
    change 𝟙 X ▷ _ ≫ (β_ X _).hom = (β_ _ X).inv ≫ _ ◁ 𝟙 X
    simpa using (centralizes_iff_braiding _ _).mp (h U)⟩
  hom_inv_id := Hom.ext (Category.id_comp _)
  inv_hom_id := Hom.ext (Category.id_comp _)

/-- Membership in the intersection of the two section images detects
centralization, independently of the chosen isomorphism of underlying objects. -/
theorem centralizes_of_sectionIso {X Y : C} (e : (positive F).obj X ≅ (negative F).obj Y) (U : D) :
    Centralizes X (F.obj U) := by
  let f : X ≅ Y := (forget F).mapIso e
  let T := F.obj U
  have comm := e.hom.comm U
  change f.hom ▷ T ≫ (β_ T Y).inv = (β_ X T).hom ≫ T ◁ f.hom at comm
  have nat := BraidedCategory.braiding_naturality_right T f.hom
  change T ◁ f.hom ≫ (β_ T Y).hom = (β_ T X).hom ≫ f.hom ▷ T at nat
  apply (cancel_mono (f.hom ▷ T)).mp
  change ((β_ X T).hom ≫ (β_ T X).hom) ≫ f.hom ▷ T = 𝟙 _ ≫ f.hom ▷ T
  rw [Category.assoc, ← nat, ← Category.assoc, ← comm, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Category.id_comp]

theorem sectionIso_iff (X : C) :
    Nonempty ((positive F).obj X ≅ (negative F).obj X) ↔ ∀ U, Centralizes X (F.obj U) :=
  ⟨fun ⟨e⟩ => centralizes_of_sectionIso F e, fun h => ⟨sectionIso F X h⟩⟩

end RelativeCenter
end CatLib
