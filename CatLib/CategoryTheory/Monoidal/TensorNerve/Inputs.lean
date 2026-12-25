/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 11:01:36 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.TensorNerve.Intervals
public import CatLib.CategoryTheory.Monoidal.Twisting.Unital
public import Mathlib.CategoryTheory.Products.Associator
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Cartesian coordinates for the tensor diagrams of length at most four

Use left-associated products of categories, as in the twisting diagrams.
The equivalences read adjacent edges on the nose.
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

open Diagram TensorReassociation Twisting SimplexCategory Simplicial
namespace Low
variable (C : Type*) [Category* C] [MonoidalCategory C]

lemma empty_natural {X Y : Strings C 0} (f : X ⟶ Y) :
    (emptyIso X).hom ≫ f = (emptyIso Y).hom := by
  refine Diagram.Hom.ext ?_
  funext i j a
  obtain rfl : i = j := Fin.ext (by omega)
  exact f.unit i

/-- Discard the unique empty string. -/
def drop : C × Strings C 0 ≌ C :=
  CategoryTheory.Equivalence.mk (CategoryTheory.Prod.fst _ _)
    ((𝟭 C).prod' ((CategoryTheory.Functor.const _).obj (empty C)))
    (NatIso.ofComponents (fun X => Iso.prod (Iso.refl _) (emptyIso X.2).symm) (by
      intro X Y f
      refine Prod.ext ((comp_id _).trans (id_comp _).symm) ?_
      change f.2 ≫ (emptyIso Y.2).inv = (emptyIso X.2).inv ≫ 𝟙 _
      apply (cancel_epi (emptyIso X.2).hom).mp
      rw [comp_id, ← Category.assoc, empty_natural, Iso.hom_inv_id, Iso.hom_inv_id]))
    (Iso.refl _)

/-- One input. -/
def unary : Strings C 1 ≌ C := (step C 0).symm.trans (drop C)

/-- Two independent inputs. -/
def binary : Strings C 2 ≌ C × C :=
  (step C 1).symm.trans ((CategoryTheory.Equivalence.refl (C := C)).prod (unary C))

/-- Three inputs, grouped as (XY)Z. -/
def ternary : Strings C 3 ≌ (C × C) × C :=
  ((step C 2).symm.trans ((CategoryTheory.Equivalence.refl (C := C)).prod (binary C))).trans
    (CategoryTheory.prod.associativity C C C).symm

/-- Four inputs, grouped as ((XY)Z)W. -/
def quaternary : Strings C 4 ≌ ((C × C) × C) × C :=
  (((step C 3).symm.trans ((CategoryTheory.Equivalence.refl (C := C)).prod (ternary C))).trans
    (CategoryTheory.prod.associativity C (C × C) C).symm).trans
    ((CategoryTheory.prod.associativity C C C).symm.prod CategoryTheory.Equivalence.refl)

theorem read_four (X : Strings C 4) :
    (quaternary C).functor.obj X =
      (((letter X 0, letter X 1), letter X 2), letter X 3) := rfl

end Low

end CatLib.TensorNerve
