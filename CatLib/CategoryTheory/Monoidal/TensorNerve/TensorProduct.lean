/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:16:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Juxtaposition
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The cup product is the tensor product on consecutive arguments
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

open Diagram SimplexCategory Cosimplicial.Tangent

variable (F : C ⥤ D) [F.Monoidal] {m n k : ℕ} (e : m+n=k)

/-- Reassociate the total product into two consecutive blocks. -/
def divide (X : Strings C k) :
    (power F m).obj (blocks (front e) X) ⊗ (power F n).obj (blocks (back e) X) ≅
      (total F (Fin (k+1))).obj X :=
  (collapse F (X.restrict (front e).toOrderHom) ⊗ᵢ
    collapse F (X.restrict (back e).toOrderHom)) ≪≫ combine F e X

/-- Comparison with the chosen bracketing on tuples. -/
def dividePower (W : Fin k → C) :
    let X := (tuples C k).functor.obj W
    (power F m).obj (blocks (front e) X) ⊗ (power F n).obj (blocks (back e) X) ≅
      (power F k).obj W :=
  divide F e ((tuples C k).functor.obj W) ≪≫ (powerIso F k).symm.app W

variable (R : Type*) [CommRing R] [Preadditive D] [Linear R D]

@[reassoc] theorem collapse_hom (x : End (power F m)) (X : Strings C m) :
    (collapse F X).hom ≫ ((endPower F m R).symm x).asHom.app X =
      x.asHom.app ((tuples C m).inverse.obj X) ≫ (collapse F X).hom := by
  rw [endPower_symm_app, Iso.hom_inv_id_assoc]

theorem divide_hom (x : End (power F m)) (y : End (power F n)) (X : Strings C k) :
    (divide F e X).hom ≫
        (act (front e).toOrderHom ((endPower F m R).symm x) *
          act (back e).toOrderHom ((endPower F n R).symm y)).asHom.app X =
      (x.asHom.app (blocks (front e) X) ⊗ₘ y.asHom.app (blocks (back e) X)) ≫
        (divide F e X).hom := by
  simp only [divide, Iso.trans_hom, tensorIso_hom, Category.assoc, combine_hom]
  rw [← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom,
    tensorHom_comp_tensorHom, collapse_hom, collapse_hom]

variable [MonoidalPreadditive D] [MonoidalLinear R D]

theorem cup_power (x : End (power F m)) (y : End (power F n)) :
    cup (powerAlgebra F R) e x y =
      endPower F k R (act (front e).toOrderHom ((endPower F m R).symm x) *
        act (back e).toOrderHom ((endPower F n R).symm y)) := by
  rw [map_mul]
  rfl

/-- Davydov §5, including a block of length zero. -/
theorem cup_power_app (x : End (power F m)) (y : End (power F n)) (W : Fin k → C) :
    let X := (tuples C k).functor.obj W
    (dividePower F e W).hom ≫
        (cup (powerAlgebra F R) e x y : End (power F k)).asHom.app W =
      (x.asHom.app (blocks (front e) X) ⊗ₘ y.asHom.app (blocks (back e) X)) ≫
        (dividePower F e W).hom := by
  dsimp only
  rw [cup_power, endPower_app]
  simp only [dividePower, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc, divide_hom, Category.assoc]

end CatLib.TensorNerve
