/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:17:00 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.TensorProduct
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Products evaluated on consecutive parts of a tuple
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

variable {m n k : ℕ}

/-- Restriction to a consecutive block starting at index p. -/
def part (p : ℕ) (h : p + m ≤ k) (W : Fin k → C) (i : Fin m) : C :=
  W ⟨p+i.val, by omega⟩

theorem part_blocks (p : ℕ) (h : p + m ≤ k) (X : Strings C k) :
    part p h ((tuples C k).inverse.obj X) = blocks (segment p h) X := by
  funext i
  unfold part
  rw [tuple_entry, blocks_entry]

def partIso (p : ℕ) (h : p + m ≤ k) (W : Fin k → C) :
    part p h W ≅ blocks (segment p h) ((tuples C k).functor.obj W) :=
  (show part p h W ≅ part p h ((tuples C k).inverse.obj ((tuples C k).functor.obj W)) from
    CategoryTheory.Pi.isoMk fun i => CategoryTheory.Pi.isoApp ((tuples C k).unitIso.app W)
      ⟨p+i.val, by omega⟩) ≪≫ eqToIso (part_blocks p h _)

variable (F : C ⥤ D) [F.Monoidal] (e : m+n=k)

abbrev initialPart (W : Fin k → C) := part 0 (show 0 + m ≤ k by omega) W

abbrev finalPart (W : Fin k → C) := part m e.le W

/-- Split the tuple at index m and reassemble its two products. -/
def concatenate (W : Fin k → C) :
    (power F m).obj (initialPart e W) ⊗ (power F n).obj (finalPart e W) ≅ (power F k).obj W :=
  ((power F m).mapIso (partIso 0 (show 0 + m ≤ k by omega) W) ⊗ᵢ
    (power F n).mapIso (partIso m e.le W)) ≪≫ dividePower F e W

variable (R : Type*) [CommRing R] [Preadditive D] [Linear R D]
  [MonoidalPreadditive D] [MonoidalLinear R D]

/-- The cosimplicial cup is literal tensor product, up to the comparison of bracketings. -/
theorem cup_tensor (x : End (power F m)) (y : End (power F n)) (W : Fin k → C) :
    (concatenate F e W).hom ≫
        (cup (powerAlgebra F R) e x y : End (power F k)).asHom.app W =
      (x.asHom.app (initialPart e W) ⊗ₘ y.asHom.app (finalPart e W)) ≫
        (concatenate F e W).hom := by
  simp only [concatenate, Iso.trans_hom, tensorIso_hom, CategoryTheory.Functor.mapIso_hom,
    Category.assoc, cup_power_app]
  erw [← Category.assoc, tensorHom_comp_tensorHom, x.asHom.naturality,
    y.asHom.naturality, ← tensorHom_comp_tensorHom, Category.assoc]

end CatLib.TensorNerve
