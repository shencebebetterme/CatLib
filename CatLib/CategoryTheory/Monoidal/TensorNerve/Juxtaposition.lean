/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:15:17 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Intervals
public import CatLib.Algebra.Cosimplicial.Tangent.Cup
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Cup products on complementary intervals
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

namespace Diagram
variable (X : Diagram D I) {i j k l r s : I} (a : i ≤ j) (b : k ≤ l)
  (hi : r = i) (hj : j = k) (hl : l = s)

/-- Multiply two consecutive intervals with specified endpoints. -/
def join : X.edge a ⊗ X.edge b ≅ X.edge (hi.le.trans (a.trans (hj.le.trans (b.trans hl.le)))) := by
  subst r k s
  exact X.mul a b

@[reassoc] theorem join_hom (x : X.edge a ⟶ X.edge a) (y : X.edge b ⟶ X.edge b) :
    (X.join a b hi hj hl).hom ≫
      X.extend (hi.le.trans (a.trans hj.le)) b hl.le y ≫
      X.extend hi.le a (hj.le.trans (b.trans hl.le)) x =
    (x ⊗ₘ y) ≫ (X.join a b hi hj hl).hom := by
  subst r k s
  change (X.mul a b).hom ≫ X.extend a b (le_refl _) y ≫ X.extend (le_refl _) a b x =
    (x ⊗ₘ y) ≫ (X.mul a b).hom
  rw [extend, extend, append_self, prepend_self, mul_prepend_assoc, mul_append,
    tensorHom_def', Category.assoc]

end Diagram

section
variable {m n k : ℕ} (e : m+n=k)

theorem front_bot : (front e).toOrderHom ⊥ = ⊥ := rfl

theorem front_back : (front e).toOrderHom ⊤ = (back e).toOrderHom ⊥ := by
  apply Fin.ext
  change 0 + m = m + 0
  omega

theorem back_top : (back e).toOrderHom ⊤ = ⊤ := Fin.ext e

end

variable (F : C ⥤ D) [F.Monoidal] {m n k : ℕ} (e : m+n=k)

/-- Multiply the first block with the second block in the image diagram. -/
def combine (X : Strings C k) :
    (total F (Fin (m+1))).obj (X.restrict (front e).toOrderHom) ⊗
      (total F (Fin (n+1))).obj (X.restrict (back e).toOrderHom) ≅
        (total F (Fin (k+1))).obj X :=
  (image F X).join ((front e).toOrderHom.monotone bot_le)
    ((back e).toOrderHom.monotone bot_le) (front_bot e).symm (front_back e) (back_top e)

@[reassoc] theorem combine_hom (x : Cochains F (Fin (m+1))) (y : Cochains F (Fin (n+1)))
    (X : Strings C k) :
    (combine F e X).hom ≫ (act (front e).toOrderHom x * act (back e).toOrderHom y).asHom.app X =
      (x.asHom.app (X.restrict (front e).toOrderHom) ⊗ₘ
        y.asHom.app (X.restrict (back e).toOrderHom)) ≫ (combine F e X).hom :=
  (image F X).join_hom ((front e).toOrderHom.monotone bot_le)
    ((back e).toOrderHom.monotone bot_le) (front_bot e).symm (front_back e) (back_top e)
    (x.asHom.app (X.restrict (front e).toOrderHom)) (y.asHom.app (X.restrict (back e).toOrderHom))

variable (R : Type*) [CommRing R] [Preadditive D] [Linear R D]
  [MonoidalPreadditive D] [MonoidalLinear R D]

theorem cup_hom (x : Cochains F (Fin (m+1))) (y : Cochains F (Fin (n+1))) (X : Strings C k) :
    (combine F e X).hom ≫ (cup (endomorphisms F R) e x y : Cochains F (Fin (k+1))).asHom.app X =
      (x.asHom.app (X.restrict (front e).toOrderHom) ⊗ₘ
        y.asHom.app (X.restrict (back e).toOrderHom)) ≫ (combine F e X).hom :=
  combine_hom F e x y X

end CatLib.TensorNerve
