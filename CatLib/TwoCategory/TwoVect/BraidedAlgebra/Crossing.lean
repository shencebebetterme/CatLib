/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:11:08 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # A bifunctor presentation of braidings

Naturality in the two variables is exactly naturality on the product
category. The two hexagons are the remaining conditions on the crossing.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

variable (C : Type*) [Category* C] [MonoidalCategory C]

/-- A crossing is a natural isomorphism `x ⊗ y ≅ y ⊗ x`. -/
abbrev Crossing := MonoidalCategory.tensor C ≅
  CategoryTheory.Prod.swap C C ⋙ MonoidalCategory.tensor C

namespace Crossing
variable {C}

/-- Evaluate the natural isomorphism on a pair `(x,y)`. -/
def atPair (b : Crossing C) (x y : C) : x ⊗ y ≅ y ⊗ x := b.app (x,y)

/-- A crossing is compatible with the associator in both variables. -/
structure Hexagons (b : Crossing C) : Prop where
  forward (x y z : C) :
    (α_ x y z).hom ≫ (atPair b x (y ⊗ z)).hom ≫ (α_ y z x).hom =
      (atPair b x y).hom ▷ z ≫ (α_ y x z).hom ≫ y ◁ (atPair b x z).hom
  reverse (x y z : C) :
    (α_ x y z).inv ≫ (atPair b (x ⊗ y) z).hom ≫ (α_ z x y).inv =
      x ◁ (atPair b y z).hom ≫ (α_ x z y).inv ≫ (atPair b x z).hom ▷ y

/-- On the product category, naturality tested on `(𝟙 x, f)` and `(f, 𝟙 y)`
gives both naturality squares of the braiding. -/
@[instance_reducible] def braided (b : Crossing C) (h : Hexagons b) : BraidedCategory C where
  braiding := atPair b
  braiding_naturality_right x _ _ f := by
    rw [← id_tensorHom, ← tensorHom_id]
    exact b.hom.naturality (𝟙 x ×ₘ f)
  braiding_naturality_left f y := by
    rw [← tensorHom_id, ← id_tensorHom]
    exact b.hom.naturality (f ×ₘ 𝟙 y)
  hexagon_forward := h.forward
  hexagon_reverse := h.reverse

/-- A braiding is natural for all arrows `(f,g)` in the product. -/
def ofBraided (a : BraidedCategory C) : {b : Crossing C // Hexagons b} := by
  letI := a
  exact ⟨NatIso.ofComponents (fun p => β_ p.1 p.2)
    (fun f => BraidedCategory.braiding_naturality f.1 f.2),
    BraidedCategory.hexagon_forward, BraidedCategory.hexagon_reverse⟩

/-- Identifies actual structures, including the choice of crossing. -/
def equiv (C : Type*) [Category* C] [MonoidalCategory C] :
    {b : Crossing C // Hexagons b} ≃ BraidedCategory C where
  toFun b := braided b.1 b.2
  invFun := ofBraided
  left_inv b := by
    apply Subtype.ext
    apply Iso.ext
    apply NatTrans.ext
    rfl
  right_inv _ := rfl

end Crossing
end CatLib.TwoCategory.TwoVect
