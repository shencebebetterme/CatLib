/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:13:21 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PentagonInduction
public import Mathlib.CategoryTheory.Monoidal.Transport

/-! # Checking the pentagon by a faithful realization

A tensor bifunctor with natural reassociation on `H` may be given before
unit constraints or a pentagon. A faithful realization `J : H ⥤ C` in
a monoidal category that intertwines these maps via tensor comparisons
already forces the pentagon. This is the part of Mathlib's
`Monoidal.induced` argument independent of all unit data.
-/

@[expose] public section
open CategoryTheory MonoidalCategory
namespace CatLib.TensorReassociation

variable {H C : Type*} [Category* H] [Category* C] [MonoidalCategory C]
    (A : TensorReassociation H) (J : H ⥤ C)
    (μ : ∀ X Y, J.obj X ⊗ J.obj Y ≅ J.obj (A.tensor X Y))

/-- A realization that intertwines associators determines the image of every
reassociation map by the ambient associator and the two iterated tensorators. -/
theorem map_reassociation
    (assoc : ∀ X Y Z, (μ X Y).hom ▷ J.obj Z ≫ (μ (A.tensor X Y) Z).hom ≫ J.map (A.α X Y Z) =
      (α_ (J.obj X) (J.obj Y) (J.obj Z)).hom ≫ J.obj X ◁ (μ Y Z).hom ≫
        (μ X (A.tensor Y Z)).hom) (X Y Z : H) :
    J.map (A.α X Y Z) =
      (μ (A.tensor X Y) Z).inv ≫ (μ X Y).inv ▷ J.obj Z ≫
        (α_ (J.obj X) (J.obj Y) (J.obj Z)).hom ≫ J.obj X ◁ (μ Y Z).hom ≫
          (μ X (A.tensor Y Z)).hom := by
  rw [← assoc X Y Z, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc]

variable
    (natural : ∀ {X Y X' Y'} (f : X ⟶ Y) (g : X' ⟶ Y'),
      (J.map f ⊗ₘ J.map g) ≫ (μ Y Y').hom = (μ X X').hom ≫ J.map (A.map f g))
    (assoc : ∀ X Y Z, (μ X Y).hom ▷ J.obj Z ≫ (μ (A.tensor X Y) Z).hom ≫ J.map (A.α X Y Z) =
      (α_ (J.obj X) (J.obj Y) (J.obj Z)).hom ≫ J.obj X ◁ (μ Y Z).hom ≫
        (μ X (A.tensor Y Z)).hom)

include natural assoc

/-- Both pentagon paths have the same image under a realization, even
when `J` is not faithful. -/
theorem map_pentagon (W X Y Z : H) :
    J.map (A.right (A.α W X Y) Z ≫ A.α W (A.tensor X Y) Z ≫ A.left W (A.α X Y Z)) =
      J.map (A.α (A.tensor W X) Y Z ≫ A.α W X (A.tensor Y Z)) := by
  have left (X : H) {Y Y' : H} (f : Y ⟶ Y') :
      J.map (A.left X f) = (μ X Y).inv ≫ J.obj X ◁ J.map f ≫ (μ X Y').hom := by
    rw [← id_tensorHom, ← J.map_id, natural, Iso.inv_hom_id_assoc]
  have right {X X' : H} (f : X ⟶ X') (Y : H) :
      J.map (A.right f Y) = (μ X Y).inv ≫ J.map f ▷ J.obj Y ≫ (μ X' Y).hom := by
    rw [← tensorHom_id, ← J.map_id, natural, Iso.inv_hom_id_assoc]
  simp only [J.map_comp, right, left, A.map_reassociation J μ assoc,
    comp_whiskerRight, whisker_assoc, Category.assoc, whiskerLeft_comp,
    Iso.hom_inv_id_assoc, whiskerLeft_hom_inv_assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id_assoc, Iso.cancel_iso_inv_left]
  slice_lhs 5 6 => rw [← whiskerLeft_comp, hom_inv_whiskerRight]
  rw [whisker_exchange_assoc]
  simp

/-- A tensor comparison with a genuine monoidal category forces every
pentagon on the source whenever the realizing functor is faithful.
No tensor unit in `H` or inverse to `A.α` is assumed. -/
theorem pentagon_of_faithful [J.Faithful] :
    ∀ Z, A.PentagonAt Z :=
  fun Z W X Y => J.map_injective (A.map_pentagon J μ natural assoc W X Y Z)

end CatLib.TensorReassociation
