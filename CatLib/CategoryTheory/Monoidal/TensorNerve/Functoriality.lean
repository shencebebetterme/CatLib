/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:30:42 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Image
public import CatLib.CategoryTheory.Monoidal.TensorNerve.Extension
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Extension of interval maps commutes with monoidal functors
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

namespace Diagram
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.Monoidal
variable (F : C ⥤ D) [F.Monoidal] (X : Diagram C I)
  {i j k l : I} (a : i ≤ j) (b : j ≤ k) (c : k ≤ l)

theorem map_prepend (s : X.edge b ⟶ X.edge b) :
    F.map (X.prepend a b s) = (image F X).prepend a b (F.map s) := by
  apply (cancel_epi ((image F X).mul a b).hom).mp
  rw [mul_prepend]
  change (μ F _ _ ≫ F.map (X.mul a b).hom) ≫ _ =
    F.obj (X.edge a) ◁ F.map s ≫ μ F _ _ ≫ F.map (X.mul a b).hom
  rw [Category.assoc, ← F.map_comp, mul_prepend, F.map_comp, μ_natural_right_assoc]

theorem map_append (s : X.edge a ⟶ X.edge a) :
    F.map (X.append a b s) = (image F X).append a b (F.map s) := by
  apply (cancel_epi ((image F X).mul a b).hom).mp
  rw [mul_append]
  change (μ F _ _ ≫ F.map (X.mul a b).hom) ≫ _ =
    F.map s ▷ F.obj (X.edge b) ≫ μ F _ _ ≫ F.map (X.mul a b).hom
  rw [Category.assoc, ← F.map_comp, mul_append, F.map_comp, μ_natural_left_assoc]

theorem map_extend (s : X.edge b ⟶ X.edge b) :
    F.map (X.extend a b c s) = (image F X).extend a b c (F.map s) := by
  rw [extend, map_append, map_prepend, extend]

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
  {R : A ⥤ C} {S : A ⥤ B} {G : B ⥤ D} [R.Monoidal] [S.Monoidal] [G.Monoidal]

variable {F} in
/-- The comparison of a monoidal square evaluated on every interval. -/
def square (t : R ⋙ F ⟶ S ⋙ G) [t.IsMonoidal] (Y : Diagram A I) :
    image F (image R Y) ⟶ image G (image S Y) where
  app a := t.app (Y.edge a)
  unit i := by
    have h := t.naturality (Y.unit i).hom
    have e := NatTrans.IsMonoidal.unit (τ := t)
    rw [comp_ε, comp_ε] at e
    simp only [image, Iso.trans_hom, εIso_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Functor.map_comp, Category.assoc]
    simp only [CategoryTheory.Functor.comp_map] at h
    rw [h, ← Category.assoc, ← Category.assoc, e, Category.assoc]
  mul a b := by
    have h := t.naturality (Y.mul a b).hom
    have e := NatTrans.IsMonoidal.tensor (τ := t) (Y.edge a) (Y.edge b)
    rw [comp_μ, comp_μ] at e
    simp only [image, Iso.trans_hom, μIso_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Functor.map_comp, Category.assoc]
    simp only [CategoryTheory.Functor.comp_map] at h
    rw [h, ← Category.assoc, ← Category.assoc, e, Category.assoc, Category.assoc]

end Diagram

end CatLib.TensorNerve
