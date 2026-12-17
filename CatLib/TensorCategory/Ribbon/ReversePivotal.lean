/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 14:38:54 +08:00
-/
module

public import CatLib.FusionCategory.Center.Balancing
public import CatLib.TensorCategory.Ribbon.Vafa.Channels

/-! # Reversing the braiding while keeping the pivot

For `c' X Y = (c Y X)⁻¹`, the new twist at a simple `X` is the
reciprocal of the old twist at `Xᘁ`. Keeping the dual label in this
formula allows the pivotal structure to be non-spherical.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory MonoidalCategory BraidedCategory
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [BraidedCategory C]

/-- For any balancing `t`, reversing the braiding multiplies the Drinfeld
isomorphism at a simple `X` by `θ(Xᘁ) * θ(X)`. -/
theorem reverseDrinfeldIso_hom (t : BraidingTwist C) (i : SimpleClass C) :
    (@drinfeldIso C _ _ (reverseBraiding C) i.rep _ _).hom =
      (balancedTwistScalar k t (fusionDualClass k i) * balancedTwistScalar k t i) •
        (drinfeldIso i.rep).hom := by
  let X := i.rep
  let a := balancedTwistScalar k t i
  let b := balancedTwistScalar k t (fusionDualClass k i)
  let : Simple (Xᘁ : C) := simple_rightDual k X
  have sx : t.θ.hom.app X = a • 𝟙 X := (balancedTwistScalar_smul_id k t i).symm
  have sy : t.θ.hom.app (Xᘁ : C) = b • 𝟙 (Xᘁ : C) :=
    (Vafa.Balanced.twist_of_simple k t (Xᘁ : C)).symm
  have ev := t.θ.hom.naturality (ε_ X (Xᘁ))
  change ε_ X (Xᘁ) ≫ t.θ.hom.app (𝟙_ C) = t.θ.hom.app ((Xᘁ : C) ⊗ X) ≫ ε_ X (Xᘁ) at ev
  rw [twist_tensorUnit] at ev
  change ε_ X (Xᘁ) ≫ 𝟙 (𝟙_ C) = t.θ.hom.app ((Xᘁ : C) ⊗ X) ≫ ε_ X (Xᘁ) at ev
  rw [Category.comp_id, t.tensor, sy, sx] at ev
  apply (cancel_mono (λ_ ((Xᘁ : C)ᘁ : C)).inv).mp
  rw [← tensorRightHomEquiv_whiskerRight_comp_evaluation,
    ← tensorRightHomEquiv_whiskerRight_comp_evaluation (_ • _)]
  apply congrArg
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    @drinfeldIso_evaluation C _ _ (reverseBraiding C) _ i.rep, drinfeldIso_evaluation]
  change (β_ (Xᘁ : C) X).inv ≫ ε_ X (Xᘁ) =
    (b * a) • ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ))
  conv_lhs => rw [ev]
  simp [doubleBraiding, Category.assoc, MonoidalCategory.tensorHom_def, Linear.comp_smul,
    Linear.smul_comp, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, mul_smul]
  exact smul_comm ..

/-- The scalar of the balancing `u⁻¹ j` formed using the reverse braiding
`(β_ Y X).inv` and the same pivot `j`. -/
def reversePivotalTwistScalar (p : PivotalStructure C) (i : SimpleClass C) : k :=
  letI := reverseBraiding C
  balancedTwistScalar k (pivotalBraidingTwist p) i

private theorem pivotalTwistScalar_comp (p : PivotalStructure C) (i : SimpleClass C) :
    balancedTwistScalar k (pivotalBraidingTwist p) i • (drinfeldIso i.rep).hom =
      p.iso.hom.app i.rep := by
  rw [← Category.id_comp (drinfeldIso i.rep).hom, ← Linear.smul_comp, balancedTwistScalar_smul_id]
  change (p.iso.hom.app i.rep ≫ (drinfeldIso i.rep).inv) ≫ (drinfeldIso i.rep).hom = _
  simp

/-- Reversing the braiding sends the pivotal twist scalar to `θ(Xᘁ)⁻¹`. -/
theorem reversePivotalTwistScalar_eq (p : PivotalStructure C) (i : SimpleClass C) :
    reversePivotalTwistScalar k p i =
      (balancedTwistScalar k (pivotalBraidingTwist p) (fusionDualClass k i))⁻¹ := by
  let v := @drinfeldIso C _ _ (reverseBraiding C) i.rep _ _
  have hv : v.hom ≠ 0 := fun h => Simple.not_isZero i.rep (Limits.IsZero.of_mono_eq_zero _ h)
  apply smul_left_injective k hv
  have left : reversePivotalTwistScalar k p i • v.hom = p.iso.hom.app i.rep := by
    let := reverseBraiding C
    exact pivotalTwistScalar_comp k p i
  dsimp only
  rw [left, show v.hom = _ from reverseDrinfeldIso_hom k (pivotalBraidingTwist p) i,
    mul_smul, inv_smul_smul₀ (balancedTwistScalar_ne_zero k _ _), pivotalTwistScalar_comp]

end CatLib.FusionCenter
