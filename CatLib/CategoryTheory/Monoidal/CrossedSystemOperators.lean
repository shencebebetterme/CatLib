/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:07:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CrossedSystemCategory
public import CatLib.CategoryTheory.Monoidal.RightTranslationEvaluation

/-! # Neutral multiplication and line translation on tagged pairs -/

@[expose] public section
noncomputable section
namespace CatLib.CrossedSystem.LinearData
open CategoryTheory MonoidalCategory OrthogonalSum Category
open scoped Classical Prod
set_option maxHeartbeats 1200000
variable {k G D : Type*} [Field k] [Group G] [Category* D] [MonoidalCategory D]
    [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
variable (S : LinearData k G D)
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

abbrev prepend (V : D) : S.Pairs ⥤ S.Pairs :=
  fold (D := fun _ : G => D) (fun h => tensorLeft V ⋙ S.tag h)

abbrev shift (g : G) : S.Pairs ⥤ S.Pairs :=
  fold (D := fun _ : G => D) (fun h => S.data.R g h ⋙ S.tag (g*h))

section
omit [MonoidalPreadditive D] [MonoidalLinear k D]

variable {g h l m n i : G} {X Y : S.Pairs} {A B : D}

/-- It suffices to check a natural transformation on morphisms of a single degree. -/
theorem natural_by_degree {F T : S.Pairs ⥤ S.Pairs} [F.Additive] [T.Additive]
    (η : ∀ X, F.obj X ⟶ T.obj X)
    (r : ∀ (g : G) {A B : D} (f : A ⟶ B),
      F.map ((S.tag g).map f) ≫ η _ = η _ ≫ T.map ((S.tag g).map f))
    {X Y : S.Pairs} (f : X ⟶ Y) : F.map f ≫ η Y = η X ≫ T.map f := by
  obtain ⟨g,A⟩ := X
  obtain ⟨h,B⟩ := Y
  by_cases p : g = h
  · subst h
    obtain ⟨u,rfl⟩ := (S.tag g).map_surjective (X := A) (Y := B) f
    exact r g u
  · rw [orthogonal f p]
    simp

theorem tag_square (p : g = h) {A B C E : D} (a : A ≅ B) (b : C ≅ E)
    (f : A ⟶ C) (r : B ⟶ E) (t : f ≫ b.hom = a.hom ≫ r) :
    (S.tag g).map f ≫ (S.tagIso p b).hom = (S.tagIso p a).hom ≫ (S.tag h).map r := by
  subst h
  change _ ≫ (S.tag g).map b.hom = (S.tag g).map a.hom ≫ _
  rw [← Functor.map_comp,t,Functor.map_comp]

end

/-- Naturality of the right comparison on basis morphisms suffices. -/
theorem right_nat (F : S.Pairs ⥤ S.Pairs) [F.Additive]
    (u : ∀ X Y, F.obj (S.products.obj X Y) ≅ S.products.obj (F.obj X) Y)
    (t : ∀ (g h : G) {A B C E : D} (a : A ⟶ B) (b : C ⟶ E),
      F.map ((S.tag (g*h)).map (S.data.mulMap g h a b)) ≫ (u ⟨g,B⟩ ⟨h,E⟩).hom =
        (u ⟨g,A⟩ ⟨h,C⟩).hom ≫ S.products.map (F.map ((S.tag g).map a)) ((S.tag h).map b))
    {X X' Y Y' : S.Part} (f : X ⟶ X') (r : Y ⟶ Y') :
    F.map (S.products.map f r) ≫ (u X' Y').hom =
      (u X Y).hom ≫ S.products.map (F.map f) r := by
  obtain ⟨g,A⟩ := X
  obtain ⟨j,B⟩ := X'
  obtain ⟨h,C⟩ := Y
  obtain ⟨l,E⟩ := Y'
  by_cases a : g = j
  case neg =>
    rw [show f = 0 from orthogonal f a]
    simp
  by_cases b : h = l
  case neg =>
    rw [show r = 0 from orthogonal r b]
    simp
  subst j l
  obtain ⟨x,rfl⟩ := (S.tag g).map_surjective (X := A) (Y := B) f
  obtain ⟨y,rfl⟩ := (S.tag h).map_surjective (X := C) (Y := E) r
  change F.map (S.products.map ((S.tag g).map x) ((S.tag h).map y)) ≫ _ = _
  rw [S.products_map]
  exact t g h x y

theorem inv_app (X Y Z : S.Part) : (α_ X Y Z).inv = (S.app X Y Z).hom :=
  congrArg Iso.inv (show (α_ X Y Z) = (S.app X Y Z).symm from Iso.ext rfl)

namespace Chart
open PreData.Chart
variable {S} {X Y Z : S.Pairs} {g h l m n i : G} {A B C : D}

def _root_.CatLib.CrossedSystem.PreData.Chart.pre (x : S.Chart X h A) (V : D) : S.Chart ((S.prepend V).obj X) h (V ⊗ A) :=
  ⟨(S.prepend V).mapIso x.iso⟩

def _root_.CatLib.CrossedSystem.PreData.Chart.act (x : S.Chart X h A) (p : g*h = m) :
    S.Chart ((S.shift g).obj X) m ((S.data.R g h).obj A) :=
  ⟨(S.shift g).mapIso x.iso ≪≫ S.tagIso p (Iso.refl _)⟩

variable {x : S.Chart X h A} {y : S.Chart Y h B} {f : X ⟶ Y} {u : A ⟶ B}

omit [MonoidalLinear k D] in
theorem _root_.CatLib.CrossedSystem.PreData.Chart.Tracks.pre (a : x.Tracks y f u) (V : D) :
    (x.pre V).Tracks (y.pre V) ((S.prepend V).map f) (V ◁ u) := by
  unfold Tracks at *
  change _ ≫ (S.prepend V).map y.iso.hom = (S.prepend V).map x.iso.hom ≫ _
  rw [← Functor.map_comp,a,Functor.map_comp]
  simp only [prepend,PreData.tag,fold_map,Functor.comp_map]
  rfl

omit [MonoidalLinear k D] in
theorem _root_.CatLib.CrossedSystem.PreData.Chart.Tracks.act (a : x.Tracks y f u) (p : g*h = m) :
    (x.act p).Tracks (y.act p) ((S.shift g).map f) ((S.data.R g h).map u) := by
  subst m
  unfold Tracks at *
  change _ ≫ (S.shift g).map y.iso.hom ≫ (S.tag _).map (𝟙 _) =
    ((S.shift g).map x.iso.hom ≫ (S.tag _).map (𝟙 _)) ≫ _
  erw [CategoryTheory.Functor.map_id,CategoryTheory.Functor.map_id,comp_id,comp_id,
    ← Functor.map_comp,a,Functor.map_comp]
  simp only [shift,PreData.tag,fold_map,Functor.comp_map]

end Chart

end CatLib.CrossedSystem.LinearData
