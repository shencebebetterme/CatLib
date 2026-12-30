/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:12:14 +08:00
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-! # Recovering an under category from an initial object

If a functor identifies its source with the category of objects under
some object of the target, then the canonical lift under the image of
the initial object is an equivalence. This removes the choice of the
comparison with the given under category.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] {A : D} {I : C}

/-- The structure map of an initial object under `A` is invertible. -/
theorem isIso_under_hom_of_isInitial {T : Under A} (h : IsInitial T) : IsIso T.hom := by
  let f := h.to (Under.mk (𝟙 A))
  let g : Under.mk (𝟙 A) ⟶ T := Under.homMk T.hom (Category.id_comp _)
  exact ⟨f.right, Under.w f, congrArg (·.right) (h.hom_ext (f ≫ g) (𝟙 T))⟩

/-- Lift along the canonical arrows from the given initial object. -/
def underInitial (F : C ⥤ D) (h : IsInitial I) : C ⥤ Under (F.obj I) :=
  (Under.equivalenceOfIsInitial h).inverse ⋙ Under.post (X := I) F

/-- A presentation of `F` by an under category implies that its
canonical lift is an equivalence. -/
theorem underInitial_isEquivalence {F : C ⥤ D} (h : IsInitial I)
    (E : C ≌ Under A) (e : F ≅ E.functor ⋙ Under.forget A) :
    (underInitial F h).IsEquivalence := by
  let T := E.functor.obj I
  have : IsIso T.hom := isIso_under_hom_of_isInitial (h.isInitialObj E.functor I)
  let i : F.obj I ≅ A := e.app I ≪≫ (asIso T.hom).symm
  let H := E.functor ⋙ Under.map i.hom
  have w (X : C) : ((underInitial F h).obj X).hom ≫ (e.app X).hom = (H.obj X).hom := by
    change F.map (h.to X) ≫ e.hom.app X =
      (e.hom.app I ≫ inv T.hom) ≫ (E.functor.obj X).hom
    rw [e.hom.naturality, Category.assoc]
    have p : T.hom ≫ (E.functor.map (h.to X)).right = (E.functor.obj X).hom := Under.w _
    rw [← p, IsIso.inv_hom_id_assoc]
    rfl
  let j : underInitial F h ≅ H := NatIso.ofComponents
    (fun X => Under.isoMk (e.app X) (w X)) (fun {X Y} f => Under.UnderMorphism.ext (e.hom.naturality f))
  exact Functor.isEquivalence_of_iso j.symm

/-- Giving an extension under an arrow is the same as giving an
extension under its target. -/
theorem underPost_forget_isEquivalence (B : Under A) :
    (Under.post (X := B) (Under.forget A)).IsEquivalence where
  full := ⟨by
    intro X Y f
    have e : X.hom.right ≫ f.right = Y.hom.right := Under.w f
    let g : X.right ⟶ Y.right := Under.homMk f.right (by
      rw [← Under.w X.hom, ← Under.w Y.hom, Category.assoc, e])
    exact ⟨Under.homMk g (Under.UnderMorphism.ext e), Under.UnderMorphism.ext rfl⟩⟩
  essSurj := ⟨fun Y => by
    let g : B ⟶ Under.mk (B.hom ≫ Y.hom) := Under.homMk Y.hom rfl
    exact ⟨Under.mk g, ⟨Iso.refl _⟩⟩⟩

/-- If the comparison under the initial object is an equivalence, then the
functor identifies categories of extensions under every object. -/
theorem underPost_of_underInitial {F : C ⥤ D} (h : IsInitial I)
    [(underInitial F h).IsEquivalence] (B : C) :
    (Under.post (X := B) F).IsEquivalence := by
  let G := underInitial F h
  let := underPost_forget_isEquivalence (G.obj B)
  exact inferInstanceAs
    ((Under.post (X := B) G ⋙ Under.post (X := G.obj B) (Under.forget (F.obj I))).IsEquivalence)

end CatLib
