/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:58:58 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.ChangeOfSource
public import CatLib.CategoryTheory.Monoidal.TensorNerve.CoordinateChange
public import CatLib.Algebra.Cosimplicial.Tangent.Tensor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Changing the source of a monoidal functor

Precomposition with a monoidal equivalence induces an isomorphism of
cosimplicial algebras on actual tensor powers, in all degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorNerve
open CategoryTheory Category MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {I J K : Type*} [Preorder I] [Preorder J] [Preorder K]
variable {A : Type*} [Category* A] [MonoidalCategory A]
open Diagram Cosimplicial
variable (G : A ⥤ C) [G.Monoidal] (F : C ⥤ D) [F.Monoidal]

open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal

/-- Successive images have the same multiplication as the composite image. -/
def imageComp (X : Diagram A I) :
    image (G ⋙ F) X ⟶ image F (image G X) where
  app _ := 𝟙 _
  unit i := by
    simp only [image, Iso.trans_hom, εIso_hom, CategoryTheory.Functor.mapIso_hom,
      comp_ε, CategoryTheory.Functor.comp_map, comp_id, Category.assoc, F.map_comp]
  mul a b := by
    simp only [image, Iso.trans_hom, μIso_hom, CategoryTheory.Functor.mapIso_hom, comp_μ,
      CategoryTheory.Functor.comp_map, comp_id, Category.assoc, F.map_comp, id_tensorHom_id, id_comp]

theorem extend_comp_image (X : Diagram A I) {i j l m : I}
    (a : i ≤ j) (b : j ≤ l) (c : l ≤ m) (s : F.obj (G.obj (X.edge b)) ⟶ F.obj (G.obj (X.edge b))) :
    (image (G ⋙ F) X).extend a b c s = (image F (image G X)).extend a b c s := by
  have p := extend_natural a b c (imageComp G F X) (s := s) (t := s)
    ((id_comp s).trans (comp_id s).symm)
  exact (comp_id _).symm.trans (p.symm.trans (id_comp _))

variable (k : Type*) [CommRing k] [Preadditive D] [Linear k D] [G.IsEquivalence]

/-- Restrict a natural transformation to the images of strings. -/
def restrictStrings (n : ℕ) :
    Cochains F (Fin (n+1)) ≃ₐ[k] Cochains (G ⋙ F) (Fin (n+1)) :=
  endAlgEquivOfPrecomp k (mapStrings G n) (total F (Fin (n+1)))

omit [MonoidalCategory D] [F.Monoidal] in
theorem restrictStrings_app {n : ℕ} (t : Cochains F (Fin (n+1))) (X : Strings A n) :
    (restrictStrings G F k n t).asHom.app X = t.asHom.app (image G X) := rfl

variable [MonoidalPreadditive D] [MonoidalLinear k D]

/-- Precomposition, on coherent interval diagrams. -/
def precompose : Tangent.AlgebraIso (endomorphisms F k) (endomorphisms (G ⋙ F) k) where
  app N := restrictStrings G F k N.len
  natural _ _ := cochain_ext fun X => extend_comp_image G F X _ _ _ _

/-- Precomposition, on ordinary tuples. -/
def precomposePowers : Tangent.AlgebraIso (powerAlgebra F k) (powerAlgebra (G ⋙ F) k) :=
  (algebraCoordinates F k).symm.trans
    ((precompose G F k).trans (algebraCoordinates (G ⋙ F) k))

end CatLib.TensorNerve
