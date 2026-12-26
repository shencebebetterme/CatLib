/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 01:26:06 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Center

/-! # The unit constraint of a half-braiding

Apply the unit law of the braiding in the Drinfeld center and take its underlying morphism.
-/

@[expose] public section
namespace CategoryTheory.HalfBraiding
open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Multiplicativity and naturality determine the component at the tensor unit. -/
theorem β_unit_hom {X : C} (b : HalfBraiding X) :
    (b.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := by
  let Z : Center C := ⟨X, b⟩
  calc
    _ = (β_ Z (𝟙_ (Center C))).hom.f := rfl
    _ = _ := by
      rw [braiding_tensorUnit_right, Center.comp_f, Center.rightUnitor_hom_f, Center.leftUnitor_inv_f]
      rfl

end CategoryTheory.HalfBraiding
