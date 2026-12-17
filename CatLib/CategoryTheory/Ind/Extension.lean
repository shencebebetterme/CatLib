/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:04:59 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Points
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.ObjectProperty.FunctorCategory.PreservesLimits

/-! # Pointwise extension to the ind-completion

The pointwise left Kan extension evaluates at X by taking a colimit over
the representable points of X. We use its universal property also after a
functor preserving filtered colimits, for example evaluation in a functor category.
-/

@[expose] public section
noncomputable section
namespace CatLib.IndTensor
open CategoryTheory Limits Opposite
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {C : Type u} [SmallCategory C]
local notation "J" => Ind.yoneda (C := C)

variable {D : Type v} [Category.{u} D] [HasColimits D] (F : C ⥤ D)
    {A B : C} {X Y : Ind C}

abbrev extend : Ind C ⥤ D := (J).pointwiseLeftKanExtension F

/-- The leg of the colimit indexed by a point. -/
def leg (x : (J).obj A ⟶ X) : F.obj A ⟶ (extend F).obj X :=
  ((J).pointwiseLeftKanExtensionUnit F).app A ≫ (extend F).map x

@[reassoc] theorem leg_pre (a : A ⟶ B) (x : (J).obj B ⟶ X) :
    F.map a ≫ leg F x = leg F ((J).map a ≫ x) := by
  rw [leg, leg, ← Category.assoc, NatTrans.naturality, Functor.comp_map, Category.assoc,
    ← Functor.map_comp]

@[reassoc] theorem leg_post (x : (J).obj A ⟶ X) (f : X ⟶ Y) :
    leg F x ≫ (extend F).map f = leg F (x ≫ f) := by
  rw [leg, leg, Category.assoc, ← Functor.map_comp]

instance leg_id_isIso (A : C) : IsIso (leg F (𝟙 ((J).obj A))) := by
  erw [leg, (extend F).map_id, Category.comp_id]
  exact ((J).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F ((J).obj A)).isIso_hom_app

variable {E : Type w} [Category.{u} E] (G : D ⥤ E) [PreservesFilteredColimits G] {Z : E}

/-- A map out of the extended functor is determined by its values on legs. -/
theorem leg_ext {f g : G.obj ((extend F).obj X) ⟶ Z}
    (h : ∀ (A : C) (x : (J).obj A ⟶ X), G.map (leg F x) ≫ f = G.map (leg F x) ≫ g) :
    f = g :=
  (isColimitOfPreserves G ((J).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F X)).hom_ext
    (fun t => h t.left t.hom)

variable (s : ∀ (A : C), (Ind.yoneda.obj A ⟶ X) → (G.obj (F.obj A) ⟶ Z))
    (compat : ∀ (A B : C) (a : A ⟶ B) (x : Ind.yoneda.obj B ⟶ X),
      G.map (F.map a) ≫ s B x = s A (Ind.yoneda.map a ≫ x))

def familyCocone : Cocone ((CostructuredArrow.proj (J) X ⋙ F) ⋙ G) where
  pt := Z
  ι :=
    { app := fun t => s t.left t.hom
      naturality := by
        intro t u f
        change G.map (F.map f.left) ≫ s u.left u.hom = s t.left t.hom ≫ 𝟙 _
        rw [Category.comp_id, compat, CostructuredArrow.w f] }

/-- Descend a family along the colimit of the points. -/
def legDesc : G.obj ((extend F).obj X) ⟶ Z :=
  (isColimitOfPreserves G ((J).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F X)).desc
    (familyCocone F G s compat)

@[reassoc] theorem leg_legDesc (x : (J).obj A ⟶ X) :
    G.map (leg F x) ≫ legDesc F G s compat = s A x := by
  unfold legDesc
  exact (isColimitOfPreserves G
    ((J).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension F X)).fac (familyCocone F G s compat) (CostructuredArrow.mk x)

end CatLib.IndTensor
