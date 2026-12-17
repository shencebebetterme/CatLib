/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 18:41:20 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braiding on products and tensor multiplication on commuting factors -/

@[expose] public section
open CategoryTheory MonoidalCategory BraidedCategory
namespace CatLib

/-- The componentwise braiding on a product of two braided categories. -/
@[instance_reducible] def productBraiding (C D : Type*) [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] :
    BraidedCategory (C × D) where
  braiding X Y := (β_ X.1 Y.1).prod (β_ X.2 Y.2)
  braiding_naturality_right X _ _ f := Prod.ext (braiding_naturality_right X.1 f.1) (braiding_naturality_right X.2 f.2)
  braiding_naturality_left f Z := Prod.ext (braiding_naturality_left f.1 Z.1) (braiding_naturality_left f.2 Z.2)
  hexagon_forward X Y Z := Prod.ext (hexagon_forward X.1 Y.1 Z.1) (hexagon_forward X.2 Y.2 Z.2)
  hexagon_reverse X Y Z := Prod.ext (hexagon_reverse X.1 Y.1 Z.1) (hexagon_reverse X.2 Y.2 Z.2)

/-- Interchange takes the componentwise crossing to the ambient crossing when
the first and last factors centralize each other. -/
theorem tensorμ_braiding_of_centralizes {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    (X Y Z W : C) (h : (β_ W X).hom = (β_ X W).inv) :
    tensorμ X Y Z W ≫ ((β_ X Z).hom ⊗ₘ (β_ Y W).hom) =
      (β_ (X ⊗ Y) (Z ⊗ W)).hom ≫ tensorμ Z W X Y := by
  simp [tensorμ, h, tensorHom_def]

end CatLib
