/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:56:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.CategoryTheory.Monoidal.UnitSections

/-! # Intertwining squares for crossings

A square compares two isomorphisms `X ⊗ Y ≅ Y ⊗ X` before either is
known to be a braiding. The two pasting lemmas below are the diagrammatic
steps needed for the two hexagons in the Eckmann–Hilton argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory MonoidalCategory RelativeHalfBraiding
open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The pair `f,g` intertwines `a,b` when crossing after `f ⊗ₘ g` is
the same as crossing first and then applying `g ⊗ₘ f`. -/
def Square {X Y X' Y' : C} (a : X ⊗ Y ≅ Y ⊗ X) (b : X' ⊗ Y' ≅ Y' ⊗ X')
    (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  (f ⊗ₘ g) ≫ b.hom = a.hom ≫ (g ⊗ₘ f)

namespace Square
variable {X Y Z X' Y' Z' X'' Y'' : C} {a : X ⊗ Y ≅ Y ⊗ X} {b : X' ⊗ Y' ≅ Y' ⊗ X'}
    {c : X'' ⊗ Y'' ≅ Y'' ⊗ X''} {f : X ⟶ X'} {g : Y ⟶ Y'} {h : Z ⟶ Z'}

/-- Paste two squares vertically along a common crossing. -/
theorem comp {i : X' ⟶ X''} {j : Y' ⟶ Y''} (s : Square a b f g) (t : Square b c i j) :
    Square a c (f ≫ i) (g ≫ j) := by
  unfold Square at *
  rw [← tensorHom_comp_tensorHom, Category.assoc, t, ← Category.assoc, s,
    Category.assoc, tensorHom_comp_tensorHom]

/-- Invert a pair of isomorphisms in an intertwining square. -/
theorem inv {i : X ≅ X'} {j : Y ≅ Y'} (s : Square a b i.hom j.hom) :
    Square b a i.inv j.inv := by
  unfold Square at *
  apply (cancel_epi (i.hom ⊗ₘ j.hom)).mp
  rw [← Category.assoc, tensorHom_comp_tensorHom, i.hom_inv_id, j.hom_inv_id,
    id_tensorHom_id, Category.id_comp, ← Category.assoc, s, Category.assoc,
    tensorHom_comp_tensorHom, i.hom_inv_id, j.hom_inv_id, id_tensorHom_id, Category.comp_id]

/-- A pair of isomorphisms determines at most one transported crossing. -/
theorem unique {d : X' ⊗ Y' ≅ Y' ⊗ X'} [IsIso f] [IsIso g]
    (s : Square a b f g) (t : Square a d f g) : b = d :=
  Iso.ext ((cancel_epi (f ⊗ₘ g)).mp (s.trans t.symm))

/-- A strong monoidal functor carries a square to a square by conjugating
the two crossings by its tensorator. -/
theorem map (s : Square a b f g) (F : C ⥤ D) [F.Monoidal] :
    Square (mapCrossing F a) (mapCrossing F b) (F.map f) (F.map g) := by
  unfold Square at *
  simp only [mapCrossing_hom, Category.assoc, μ_natural_assoc, δ_natural]
  rw [← F.map_comp_assoc, s, F.map_comp, Category.assoc]

/-- The two factors on the left cross the same object. -/
theorem product {x : X ⊗ Z ≅ Z ⊗ X} {x' : X' ⊗ Z' ≅ Z' ⊗ X'}
    {y : Y ⊗ Z ≅ Z ⊗ Y} {y' : Y' ⊗ Z' ≅ Z' ⊗ Y'}
    (s : Square x x' f h) (t : Square y y' g h) :
    Square (crossProduct x y) (crossProduct x' y') (f ⊗ₘ g) h := by
  unfold Square at *
  simp only [crossProduct, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, t,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc, s, ← whiskerRight_comp_tensorHom_assoc,
    associator_naturality]

/-- The same object crosses the two factors on the right. -/
theorem tests {x : X ⊗ Z ≅ Z ⊗ X} {x' : X' ⊗ Z' ≅ Z' ⊗ X'}
    (s : Square a b f g) (t : Square x x' f h) :
    Square (crossTests a x) (crossTests b x') f (g ⊗ₘ h) := by
  unfold Square at *
  simp only [crossTests, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, s,
    ← whiskerRight_comp_tensorHom_assoc, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc, t, ← whiskerLeft_comp_tensorHom_assoc,
    associator_inv_naturality]

end Square

/-- Conjugate a crossing along independent changes of the two objects. -/
def conjugate {X Y X' Y' : C} (a : X ⊗ Y ≅ Y ⊗ X) (i : X ≅ X') (j : Y ≅ Y') :
    X' ⊗ Y' ≅ Y' ⊗ X' := (i ⊗ᵢ j).symm ≪≫ a ≪≫ (j ⊗ᵢ i)

/-- The basic intertwining square of the conjugate crossing. -/
theorem conjugate_square {X Y X' Y' : C} (a : X ⊗ Y ≅ Y ⊗ X) (i : X ≅ X') (j : Y ≅ Y') :
    Square a (conjugate a i j) i.hom j.hom := by
  exact (Iso.hom_inv_id_assoc (i ⊗ᵢ j) _)

end CatLib.TwoCategory.Gray
