/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:11:23 +08:00
-/
module

public import CatLib.FusionCategory.Center.BraidedIndicatorProducts
public import CatLib.TensorCategory.Ribbon.Spherical

/-! # The twist on the two braided lifts into the center -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

omit [RigidCategory C] in
/-- The two embeddings of a braided category in its center centralize each other. -/
theorem braidedLifts_monodromy (X Y : C) :
    (doubleBraiding (Center.ofBraidedObj X) (@Center.ofBraidedObj C _ _ (reverseBraiding C) Y)).hom = 𝟙 _ := by
  ext
  change (β_ X Y).hom ≫ (β_ X Y).inv = 𝟙 _
  simp

variable [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
  (p : PivotalStructure C) (r : RibbonStructure C)
  (compat : ∀ X, r.θ.hom.app X ≫ (drinfeldIso X).hom = p.iso.hom.app X)
  (u : RibbonStructure (Center C)) (hu : CenterTwistInducedBy p u.toBraidingTwist)

include compat hu
omit [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] in
/-- Closing a positive crossing gives the Drinfeld isomorphism downstairs,
so the positive braided lift keeps the original ribbon twist. -/
theorem positiveBraidedLift_twist (X : C) :
    (u.θ.hom.app (Center.ofBraidedObj X)).f = r.θ.hom.app X := by
  apply (cancel_mono (drinfeldIso X).hom).mp
  rw [compat]
  have eq : centerDrinfeld (Center.ofBraidedObj X) = (drinfeldIso X).hom := by
    change (tensorRightHomEquiv X (Xᘁ) ((Xᘁ : C)ᘁ) (𝟙_ C)) ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ)) ≫ (λ_ _).hom = _
    rw [←drinfeldIso_evaluation,tensorRightHomEquiv_whiskerRight_comp_evaluation]
    simp
  rw [←eq]
  exact hu _

omit compat hu in
/-- On a simple `X`, the opposite crossing before evaluation differs by `θ_X²`. -/
theorem reverseCrossing_evaluation (i : SimpleClass C) :
    (β_ (i.repᘁ : C) i.rep).inv ≫ ε_ i.rep (i.repᘁ) =
      (twistScalar ℂ r i)^2 • ((β_ i.rep (i.repᘁ : C)).hom ≫ ε_ i.rep (i.repᘁ)) := by
  let X := i.rep
  let a := twistScalar ℂ r i
  have sx : r.θ.hom.app X = a • 𝟙 X := (twistScalar_smul_id ℂ r i).symm
  have sy : r.θ.hom.app (Xᘁ : C) = a • 𝟙 (Xᘁ : C) := by
    rw [←r.ribbon X,sx]
    simp [rightAdjointMate]
  have ev := r.θ.hom.naturality (ε_ X (Xᘁ))
  change ε_ X (Xᘁ) ≫ r.θ.hom.app (𝟙_ C) = r.θ.hom.app ((Xᘁ : C) ⊗ X) ≫ ε_ X (Xᘁ) at ev
  rw [twist_tensorUnit] at ev
  change ε_ X (Xᘁ) ≫ 𝟙 (𝟙_ C) = r.θ.hom.app ((Xᘁ : C) ⊗ X) ≫ ε_ X (Xᘁ) at ev
  rw [Category.comp_id,r.tensor,sy,sx] at ev
  change (β_ (Xᘁ : C) X).inv ≫ ε_ X (Xᘁ) = a^2 • ((β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ))
  conv_lhs => rw [ev]
  simp [doubleBraiding,Category.assoc,MonoidalCategory.tensorHom_def,Linear.comp_smul,
    Linear.smul_comp,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,pow_two,mul_smul]

/-- The reverse-braided lift of a simple has the reciprocal twist. -/
theorem negativeBraidedLift_twist [Fintype (SimpleClass C)] (i : SimpleClass C) :
    (u.θ.hom.app (@Center.ofBraidedObj C _ _ (reverseBraiding C) i.rep)).f =
      (twistScalar ℂ r i)⁻¹ • 𝟙 i.rep := by
  let Z := @Center.ofBraidedObj C _ _ (reverseBraiding C) i.rep
  let a := twistScalar ℂ r i
  have nz : a≠0 := fun h => by have norm := ribbonTwist_norm_one r i; rw [show twistScalar ℂ r i=0 from h] at norm; norm_num at norm
  have flip : centerDrinfeld Z = a^2 • (drinfeldIso i.rep).hom := by
    change (tensorRightHomEquiv i.rep (i.repᘁ) ((i.repᘁ : C)ᘁ) (𝟙_ C))
      ((β_ (i.repᘁ : C) i.rep).inv ≫ ε_ i.rep (i.repᘁ)) ≫ (λ_ _).hom = _
    rw [reverseCrossing_evaluation r i,←drinfeldIso_evaluation]
    have e := tensorRightHomEquiv_whiskerRight_comp_evaluation (a^2 • (drinfeldIso i.rep).hom)
    rw [MonoidalLinear.smul_whiskerRight,Linear.smul_comp] at e
    rw [e]
    simp
  have hh := hu Z
  rw [flip] at hh
  change (u.θ.hom.app Z).f ≫ (a^2 • (drinfeldIso i.rep).hom) = p.iso.hom.app i.rep at hh
  apply (cancel_mono (drinfeldIso i.rep).hom).mp
  have mult : a^2 • ((u.θ.hom.app Z).f ≫ (drinfeldIso i.rep).hom) =
      a • (drinfeldIso i.rep).hom := by
    rw [←Linear.comp_smul,hh,←compat i.rep,←twistScalar_smul_id ℂ r i,Linear.smul_comp]
    exact congrArg (a • ·) (Category.id_comp _)
  change (u.θ.hom.app Z).f ≫ (drinfeldIso i.rep).hom = (a⁻¹ • 𝟙 i.rep) ≫ (drinfeldIso i.rep).hom
  erw [Linear.smul_comp,Category.id_comp]
  apply (smul_right_injective _ (pow_ne_zero 2 nz))
  exact mult.trans ((congrArg (· • (drinfeldIso i.rep).hom) (show a=a^2*a⁻¹ by field_simp)).trans
    (mul_smul ..))

/-- The center twist of a braided pair is the quotient of the two original
twist scalars, even when the lifted object is reducible. -/
theorem braidedPairLift_twist [Fintype (SimpleClass C)] (i j : SimpleClass C) :
    u.θ.hom.app (braidedPairLift i.rep j.rep) =
      (twistScalar ℂ r i * (twistScalar ℂ r j)⁻¹) • 𝟙 _ := by
  let X := Center.ofBraidedObj i.rep
  let Y := @Center.ofBraidedObj C _ _ (reverseBraiding C) j.rep
  have x : u.θ.hom.app X = twistScalar ℂ r i • 𝟙 X := by
    ext
    exact (positiveBraidedLift_twist p r compat u hu _).trans (twistScalar_smul_id ℂ r i).symm
  have y : u.θ.hom.app Y = (twistScalar ℂ r j)⁻¹ • 𝟙 Y := by
    ext
    exact negativeBraidedLift_twist p r compat u hu j
  change u.θ.hom.app (X ⊗ Y) = _
  rw [u.tensor,braidedLifts_monodromy,Category.id_comp,x,y]
  simp [MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul,mul_smul]
  exact smul_comm ..

end CatLib.FusionCenter
