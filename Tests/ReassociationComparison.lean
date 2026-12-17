/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:15:00 +08:00
-/
import CatLib.CategoryTheory.Monoidal.ReassociationComparison
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # A tensor-closed full subcategory without a chosen tensor unit -/

open CategoryTheory MonoidalCategory CatLib
namespace TestReassociationComparison

variable {C : Type*} [Category* C] [MonoidalCategory C] (P : ObjectProperty C)
    (closed : ∀ {X Y}, P X → P Y → P (X ⊗ Y))

/-- Restrict the ambient tensor product to a predicate closed under binary
products. There is no hypothesis that `P (𝟙_ C)` holds. -/
def restriction : TensorReassociation P.FullSubcategory where
  tensor X Y := ⟨X.obj ⊗ Y.obj, closed X.property Y.property⟩
  map f g := P.homMk (f.hom ⊗ₘ g.hom)
  map_id X Y := P.hom_ext (id_tensorHom_id X.obj Y.obj)
  map_comp f g p q := P.hom_ext (tensorHom_comp_tensorHom f.hom g.hom p.hom q.hom)
  α X Y Z := P.homMk (α_ X.obj Y.obj Z.obj).hom
  naturality f g h := P.hom_ext (associator_naturality f.hom g.hom h.hom)

/-- The inclusion compares the restricted maps to the ambient associator. -/
example : ∀ Z, (restriction P closed).PentagonAt Z := by
  apply (restriction P closed).pentagon_of_faithful P.ι (fun _ _ => Iso.refl _)
  · intro X Y X' Y' f g
    exact (Category.comp_id (f.hom ⊗ₘ g.hom)).trans (Category.id_comp _).symm
  · intro X Y Z
    change 𝟙 _ ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom =
      (α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 _ ≫ 𝟙 _
    simp

#print axioms TensorReassociation.map_reassociation
#print axioms TensorReassociation.map_pentagon
#print axioms TensorReassociation.pentagon_of_faithful

end TestReassociationComparison
