/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularColineators

/-! # Bimodule maps specified on invertible colineators -/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor.Colineators
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {F G H : C ⥤ C}
  (d : Colineators F) (u : Colineators G) (v : Colineators H)

/-- A natural transformation of translations respecting their two colineators. -/
def map (f : F ⟶ G)
    (l : ∀ X Y, (d.left X Y).hom ≫ X ◁ f.app Y = f.app (X ⊗ Y) ≫ (u.left X Y).hom)
    (r : ∀ X Y, (d.right X Y).hom ≫ f.app X ▷ Y = f.app (X ⊗ Y) ≫ (u.right X Y).hom) :
    d.bimodule ⟶ u.bimodule where
  hom := f
  left X Y := (inverse_square _ _ (l X Y)).symm
  right Y X := (inverse_square _ _ (r X Y.unmop)).symm

/-- A multiplication constraint of translations in functional order. -/
def productIso (e : F ≅ H ⋙ G)
    (l : ∀ X Y, (d.left X Y).hom ≫ X ◁ e.hom.app Y = e.hom.app (X ⊗ Y) ≫
      G.map (v.left X Y).hom ≫ (u.left X (H.obj Y)).hom)
    (r : ∀ X Y, (d.right X Y).hom ≫ e.hom.app X ▷ Y = e.hom.app (X ⊗ Y) ≫
      G.map (v.right X Y).hom ≫ (u.right (H.obj X) Y).hom) :
    d.bimodule ≅ v.bimodule.comp u.bimodule :=
  BimoduleFunctor.isoMk e
    (fun X Y => (inverse_square _ (G.mapIso (v.left X Y) ≪≫ u.left X (H.obj Y)) (l X Y)).symm)
    (fun Y X => (inverse_square _ (G.mapIso (v.right X Y.unmop) ≪≫ u.right (H.obj X) Y.unmop)
      (r X Y.unmop)).symm)

end CatLib.BimoduleFunctor.Colineators
