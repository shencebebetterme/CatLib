/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 23:40:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.FusionTest

/-! # Coordinates for fusion on the regular module

Let G represent elements. In bimodules G is the free bimodule on one
generator and d sends that generator to its tensor square. The arrow
a ≫ T(x) is the element a ⊗ x of the induced module. Extension by b acts
on TG as right multiplication by b. These formulas do not require a
choice of representatives for the coproduct in a balanced tensor product.
-/
@[expose] public section
noncomputable section
namespace CatLib.Bimonad.Fibre
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {C D : Type*} [Category* C] [Category* D]
open MonoidalCategory Functor.OplaxMonoidal
variable [MonoidalCategory C] (T : Monad C) [IsBimonad T] {G X Y : C}
    (d : G ⟶ G ⊗ G) (a b : G ⟶ T.obj G)

def coproduct : G ⟶ T.obj G ⊗ T.obj G := a ≫ T.map d ≫ δ T.toFunctor G G

def extend (b : G ⟶ T.obj Y) : T.obj G ⟶ T.obj Y := T.map b ≫ T.μ.app Y

omit [MonoidalCategory C] [IsBimonad T] in
theorem extend_induced (y : G ⟶ Y) :
    extend T (b ≫ T.map y) = extend T b ≫ T.map y := by
  unfold extend
  erw [T.map_comp,assoc,assoc,T.mu_naturality C]

theorem coordinate_left (x : G ⟶ X) (v : G ⟶ T.obj Y) :
    (a ≫ T.map (d ≫ (x ⊗ₘ v))) ≫ leftFusion T X Y =
      coproduct T d a ≫ (T.map x ⊗ₘ extend T v) := by
  unfold coproduct leftFusion extend
  erw [T.map_comp,assoc,assoc,← δ_natural_assoc T.toFunctor,
    tensorHom_comp_whiskerLeft,assoc,assoc]

theorem coordinate_right (v : G ⟶ T.obj X) (y : G ⟶ Y) :
    (a ≫ T.map (d ≫ (v ⊗ₘ y))) ≫ rightFusion T X Y =
      coproduct T d a ≫ (extend T v ⊗ₘ T.map y) := by
  unfold coproduct rightFusion extend
  erw [T.map_comp,assoc,assoc,← δ_natural_assoc T.toFunctor,
    tensorHom_comp_whiskerRight,assoc,assoc]

/-- Hˡ(a ⊗ b) = ∑ a₁ ⊗ a₂ b, with x the generator or its image in the unit. -/
theorem left_element (x : G ⟶ X) :
    (a ≫ T.map (d ≫ (x ⊗ₘ b))) ≫ leftFusion T X G =
      coproduct T d a ≫ (T.map x ⊗ₘ extend T b) :=
  coordinate_left T d a x b

/-- Hʳ(a ⊗ b) = ∑ a₁ b ⊗ a₂, with y the generator or its image in the unit. -/
theorem right_element (y : G ⟶ Y) :
    (a ≫ T.map (d ≫ (b ⊗ₘ y))) ≫ rightFusion T G Y =
      coproduct T d a ≫ (extend T b ⊗ₘ T.map y) :=
  coordinate_right T d a b y

end CatLib.Bimonad.Fibre
