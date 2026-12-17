/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:05:20 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Mates

/-! # Changing the inverse crossing by an invertible modification

An isomorphism of positive crossings determines a unique isomorphism
of their chosen inverses which preserves the contraction starting with
the positive crossing. We use actual modifications of strong
transformations and compare the two components by mates.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

open scoped Pseudofunctor.StrongTrans

/-- Use Mathlib's category of strong transformations for the tensor
and the transposed tensor. Morphisms are modifications. -/
scoped instance crossingCategory (G : MonoidStructure B) : Category (Crossing G) :=
  Pseudofunctor.StrongTrans.homCategory (F := G.tensor)
    (G := (Bicategory.Prod.swap B B).toPseudofunctor.comp G.tensor)

namespace Crossing
variable {c d : Crossing G}

/-- Evaluate an invertible modification on `(X,Y)`. -/
def evalIso (a : c ≅ d) (X Y : B) : c.atPair X Y ≅ d.atPair X Y where
  hom := a.hom.as.app (X,Y)
  inv := a.inv.as.app (X,Y)
  hom_inv_id := congrArg (fun u : c ⟶ c => u.as.app (X,Y)) a.hom_inv_id
  inv_hom_id := congrArg (fun u : d ⟶ d => u.as.app (X,Y)) a.inv_hom_id

/-- The modification equation with both vertical maps expressed as isomorphisms. -/
theorem evalIso_naturality (a : c ≅ d) {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    whiskerLeftIso (G.map f g) (evalIso a X' Y') ≪≫ d.slide f g =
      c.slide f g ≪≫ whiskerRightIso (evalIso a X Y) (G.map g f) :=
  Iso.ext (a.hom.as.naturality (a := (X,Y)) (b := (X',Y')) (f,g))

end Crossing

namespace CrossingEquivalence
open Crossing
variable {c d : CrossingEquivalence G}

/-- At a pair of objects use the mate of the inverse comparison. -/
def comparisonAt (a : c.forward ≅ d.forward) (X Y : B) :
    c.backward.atPair X Y ≅ d.backward.atPair X Y :=
  inverseCell (c.component Y X) (d.component Y X) (evalIso a Y X)

/-- The comparison satisfies the full modification equation. -/
theorem comparisonAt_natural (a : c.forward ≅ d.forward)
    {X X' Y Y' : B} (f : X ⟶ X') (g : Y ⟶ Y') :
    G.map f g ◁ (comparisonAt (c := c) (d := d) a X' Y').hom ≫ (d.backward.slide f g).hom =
      (c.backward.slide f g).hom ≫ (comparisonAt (c := c) (d := d) a X Y).hom ▷ G.map g f := by
  have k := mate_naturality (c.component Y X) (c.component Y' X')
    (d.component Y X) (d.component Y' X') (evalIso a Y X) (evalIso a Y' X')
    (c.forward.slide g f) (d.forward.slide g f) (evalIso_naturality a g f)
  rw [mate_slide c, mate_slide d] at k
  rw [← cancel_epi (c.backward.slide f g).inv, ← cancel_mono (d.backward.slide f g).inv]
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using! k

/-- Transport an invertible modification to the chosen inverse crossings. -/
def comparison (a : c.forward ≅ d.forward) : c.backward ≅ d.backward :=
  Pseudofunctor.StrongTrans.isoMk (η := c.backward) (θ := d.backward)
    (fun X => comparisonAt (c := c) (d := d) a X.1 X.2)
    (fun {_ _} f => comparisonAt_natural (c := c) (d := d) a f.1 f.2)

/-- Preservation of the forward cancellation characterizes the comparison. -/
theorem comparison_iff (a : c.forward ≅ d.forward) (z : c.backward ≅ d.backward) :
    comparison (c := c) (d := d) a = z ↔
      ∀ X Y : B, c.cancel.cell X Y =
        whiskerRightIso (evalIso a X Y) (c.backward.atPair Y X) ≪≫
          whiskerLeftIso (d.forward.atPair X Y) (evalIso z Y X) ≪≫ d.cancel.cell X Y := by
  constructor
  · rintro rfl X Y
    exact (inverseCell_iff (c.component X Y) (d.component X Y) (evalIso a X Y) _).mp rfl
  · intro h
    refine Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun X => ?_)
    exact congrArg Iso.hom ((inverseCell_iff (c.component X.2 X.1) (d.component X.2 X.1)
      (evalIso a X.2 X.1) (evalIso z X.1 X.2)).mpr (h X.2 X.1))

/-- There is a unique invertible modification of the inverse crossings
compatible with the given comparison and forward contractions. -/
theorem existsUnique_comparison (a : c.forward ≅ d.forward) :
    ∃! z : c.backward ≅ d.backward, ∀ X Y : B, c.cancel.cell X Y =
      whiskerRightIso (evalIso a X Y) (c.backward.atPair Y X) ≪≫
        whiskerLeftIso (d.forward.atPair X Y) (evalIso z Y X) ≪≫ d.cancel.cell X Y :=
  ⟨comparison (c := c) (d := d) a, (comparison_iff (c := c) (d := d) a _).mp rfl,
    fun z hz => ((comparison_iff (c := c) (d := d) a z).mpr hz).symm⟩

/-- Two choices of inverse crossing of the same strong transformation
are related by an actual invertible modification. -/
def inverseIso (c d : CrossingEquivalence G) (h : c.forward = d.forward) :
    c.backward ≅ d.backward :=
  comparison (c := c) (d := d) (eqToIso h)

end CrossingEquivalence

/-- A syllepsis identifies any chosen reversed crossing with the original
one by an invertible modification. -/
def Syllepsis.inverseIso {b : Braiding G} (s : Syllepsis b) : b.crossing.backward ≅ b.braid :=
  b.crossing.inverseIso s.involutive rfl

end CatLib.TwoCategory.Gray
