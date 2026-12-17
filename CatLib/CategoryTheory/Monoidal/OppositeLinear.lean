/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:27:22 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Algebra.Group.TransferInstance

/-! # Linearity under reversal of the tensor product

In `Cᴹᵒᵖ`, scalar multiplication is `r • f = (r • f.unmop).mop`.
Left and right whiskering exchange roles.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [Preadditive C]

/-- Unwrapping a map in the reverse tensor category identifies its hom space with the original one. -/
def unmopHomEquiv (X Y : Cᴹᵒᵖ) : (X ⟶ Y) ≃ (X.unmop ⟶ Y.unmop) where
  toFun := Quiver.Hom.unmop
  invFun := Quiver.Hom.mop

instance : Preadditive Cᴹᵒᵖ where
  homGroup X Y := (unmopHomEquiv X Y).addCommGroup
  add_comp _ _ _ f g h := Quiver.Hom.unmop_inj (Preadditive.add_comp _ _ _ f.unmop g.unmop h.unmop)
  comp_add _ _ _ f g h := Quiver.Hom.unmop_inj (Preadditive.comp_add _ _ _ f.unmop g.unmop h.unmop)

instance : (unmopFunctor C).Additive where map_add := by intros; rfl
instance : (mopFunctor C).Additive where map_add := by intros; rfl

variable (k : Type*) [Semiring k] [Linear k C]

instance : Linear k Cᴹᵒᵖ where
  homModule X Y := by
    letI : SMul k (X ⟶ Y) := ⟨fun r f => (r • f.unmop).mop⟩
    exact Function.Injective.module k ((unmopFunctor C).mapAddHom (X := X) (Y := Y))
      Quiver.Hom.unmop_inj fun _ _ => rfl
  smul_comp _ _ _ r f g := by
    apply Quiver.Hom.unmop_inj
    exact Linear.smul_comp _ _ _ r f.unmop g.unmop
  comp_smul _ _ _ f r g := by
    apply Quiver.Hom.unmop_inj
    exact Linear.comp_smul _ _ _ f.unmop r g.unmop

instance : (unmopFunctor C).Linear k where map_smul := by intros; rfl
instance : (mopFunctor C).Linear k where map_smul := by intros; rfl

variable [MonoidalCategory C] [MonoidalPreadditive C]

instance : MonoidalPreadditive Cᴹᵒᵖ where
  whiskerLeft_zero := Quiver.Hom.unmop_inj MonoidalPreadditive.zero_whiskerRight
  zero_whiskerRight := Quiver.Hom.unmop_inj MonoidalPreadditive.whiskerLeft_zero
  whiskerLeft_add f g := Quiver.Hom.unmop_inj (MonoidalPreadditive.add_whiskerRight f.unmop g.unmop)
  add_whiskerRight f g := Quiver.Hom.unmop_inj (MonoidalPreadditive.whiskerLeft_add f.unmop g.unmop)

instance [MonoidalLinear k C] : MonoidalLinear k Cᴹᵒᵖ where
  whiskerLeft_smul X _ _ r f := Quiver.Hom.unmop_inj (MonoidalLinear.smul_whiskerRight r f.unmop X.unmop)
  smul_whiskerRight r _ _ f X := Quiver.Hom.unmop_inj (MonoidalLinear.whiskerLeft_smul X.unmop r f.unmop)
end CatLib
