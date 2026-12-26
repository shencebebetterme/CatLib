/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Modular.Simple

@[expose] public section
set_option backward.isDefEq.respectTransparency false
open CatLib
/-! # Balancing: twists, dimensions and the S-matrix -/

open CategoryTheory MonoidalCategory ExactPairing Limits

namespace CatLib.FusionCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]

section Twist

variable [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

lemma twist_eq_smul (X : C) [HasScalarEnd k X] :
    (RibbonCategory.twist X).hom = twistScalar k X • 𝟙 X :=
  (HasScalarEnd.smul_id _).symm

lemma twistScalar_congr {X Y : C} [HasScalarEnd k X] [HasScalarEnd k Y] (e : X ≅ Y) :
    twistScalar k X = twistScalar k Y := by
  rw [twistScalar, HasScalarEnd.endScalar_eq_iff, ← cancel_mono e.hom,
    ← RibbonCategory.twist_naturality e.hom, twist_eq_smul (k := k) Y]
  simp

lemma twistScalar_ne_zero (X : C) [HasScalarEnd k X] : twistScalar k X ≠ 0 := by
  intro h
  have hone : endScalar k (𝟙 X) = 1 := HasScalarEnd.map_id
  rw [← (RibbonCategory.twist X).hom_inv_id, HasScalarEnd.map_comp] at hone
  rw [show endScalar k (RibbonCategory.twist X).hom = 0 from h, zero_mul] at hone
  exact zero_ne_one hone

@[simp]
lemma twistScalar_tensorUnit [HasScalarEnd k (𝟙_ C)] : twistScalar k (𝟙_ C) = 1 := by
  rw [twistScalar, RibbonCategory.twist_tensorUnit, Iso.refl_hom, HasScalarEnd.map_id]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

omit [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] in
lemma rightAdjointMate_smul {X Y : C} [HasRightDual X] [HasRightDual Y] (c : k) (f : X ⟶ Y) :
    (c • f)ᘁ = c • fᘁ := by
  simp [rightAdjointMate]

lemma twistScalar_rightDual (X : C) [HasScalarEnd k X] [HasScalarEnd k Xᘁ] :
    twistScalar k Xᘁ = twistScalar k X := by
  rw [twistScalar, HasScalarEnd.endScalar_eq_iff, RibbonCategory.twist_rightDual, twist_eq_smul (k := k) X,
    rightAdjointMate_smul, rightAdjointMate_id]

variable [HasScalarEnd k (𝟙_ C)]

/-- The trace of the twist of an absolutely simple object. -/
lemma endScalar_catTrace_twist (X : C) [HasScalarEnd k X] :
    endScalar k (ChosenPivotal.leftTrace (RibbonCategory.twist X).hom) = twistScalar k X * qdim k X := by
  rw [twist_eq_smul (k := k) X, catTrace_eq_smul_qdim]

/-- The trace of the twist of a tensor product of two absolutely simple objects. -/
lemma endScalar_catTrace_twist_tensor (X Y : C) [HasScalarEnd k X] [HasScalarEnd k Y] :
    endScalar k (ChosenPivotal.leftTrace (RibbonCategory.twist (X ⊗ Y)).hom) =
      twistScalar k X * twistScalar k Y * hopfLinkScalar k X Y := by
  have h : (RibbonCategory.twist (X ⊗ Y)).hom =
      (twistScalar k X * twistScalar k Y) • ((β_ X Y).hom ≫ (β_ Y X).hom) := by
    rw [RibbonCategory.twist_tensor, twist_eq_smul (k := k) X, twist_eq_smul (k := k) Y]
    simp [MonoidalCategory.tensorHom_def, smul_smul, mul_comm]
  rw [h, ChosenPivotal.leftTrace_smul, endScalar_smul, hopfLinkScalar]

end Twist

end CatLib.FusionCategory
