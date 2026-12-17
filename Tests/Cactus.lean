/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:20:40 +08:00
-/
import CatLib.TensorCategory.CactusTensor

/-! # Hexagon propagation for the cactus relation -/

open CatLib CategoryTheory MonoidalCategory Limits

section
variable {C : Type*} [Category* C] [MonoidalCategory C] (c : Cactus C) (X Y Z : C)

example (h : c.good X) :
    (α_ X Y Z).inv ≫ (c.σ (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv =
      X ◁ (c.σ Y Z).hom ≫ (α_ X Z Y).inv ≫ (c.σ X Z).hom ▷ Y :=
  (c.good_iff_reverse X).mp h Y Z

example (h : c.good X) :
    (α_ Y X Z).inv ≫ (c.σ (Y ⊗ X) Z).hom ≫ (α_ Z Y X).inv =
      Y ◁ (c.σ X Z).hom ≫ (α_ Y Z X).inv ≫ (c.σ Y Z).hom ▷ X :=
  (c.good_iff_reverse_right X).mp h Y Z

example : c.good (𝟙_ C) := c.good_unit
example (hx : c.good X) (hy : c.good Y) : c.good (X ⊗ Y) := c.good_tensor hx hy
example : BraidedCategory c.good.FullSubcategory := inferInstance

variable [RigidCategory C]
example : c.good.IsClosedUnderFiniteProducts := inferInstance
example : c.good.IsClosedUnderSubobjects := inferInstance
example : c.good.IsClosedUnderQuotients := inferInstance
example : RigidCategory c.good.FullSubcategory := inferInstance
example (hx : c.good X) : c.good Xᘁ ∧ c.good (ᘁX) :=
  ⟨c.good_rightDual hx, c.good_leftDual hx⟩

end

section
variable (k : Type*) [Field k] {C : Type*} [Category* C] [TensorCategory k C] (c : Cactus C)
example : IsTensorSubcategory c.good := c.isTensorSubcategory
example : TensorCategory k c.good.FullSubcategory := c.tensorCategory k
example : IsTensorFunctor k c.good.ι := c.isTensorFunctor k
end

#print axioms Cactus.good_iff_reverse
#print axioms Cactus.good_iff_reverse_right
#print axioms Cactus.good_tensor
#print axioms Cactus.braided
#print axioms Cactus.rigid
#print axioms Cactus.tensorCategory
