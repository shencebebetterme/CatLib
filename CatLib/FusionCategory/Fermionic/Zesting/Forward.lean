/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:16:17 +08:00
-/
module

public import CatLib.Algebra.BoolSign
public import CatLib.FusionCategory.Fermionic.Zesting.Pentagon

/-! # The two hexagons for zesting -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000
variable (f : C) (w v : ℂˣ)

export CatLib.BoolSign (sign)

theorem forward (hw : (w : ℂ) * w = -1) (hv : (v : ℂ) * v = -(w : ℂ))
    (a b c : Bool) (X Y Z : C) (h : ScalarMonodromy (sign a) f X) :
    (assoc f w a b c X Y Z).hom ≫
      (crossing f v a (b ^^ c) X (tensor f b c Y Z)).hom ≫
      (assoc f w b c a Y Z X).hom =
    pair f (a ^^ b) c (crossing f v a b X Y).hom (𝟙 Z) ≫
      eqToHom (congrArg (fun g => tensor f g c (tensor f b a Y X) Z) (Bool.xor_comm a b)) ≫
      (assoc f w b a c Y X Z).hom ≫
      pair f b (a ^^ c) (𝟙 Y) (crossing f v a c X Z).hom ≫
      eqToHom (congrArg (fun g => tensor f b g Y (tensor f c a Z X)) (Bool.xor_comm a c)) := by
  change (β_ f X).hom ≫ (β_ X f).hom = (sign a : ℂ) • 𝟙 _ at h
  cases a <;> cases b <;> cases c <;>
    dsimp only [z00,z01,z10,z11,tensor] <;>
    simp only [eqToHom_refl,Category.comp_id,pair,assoc,crossing,scale,reassociate,slide,
      Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom,
      tensorHom_id,id_tensorHom,braiding_tensor_right_hom,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul,Linear.smul_comp,smul_smul]
  all_goals try solve | monoidal | congr 1; monoidal
  all_goals
    have cancel : (β_ f X).hom ▷ (Y ⊗ Z) ≫ (β_ X f).hom ▷ (Y ⊗ Z) =
        _ := (comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ (Y ⊗ Z)) h)
    have vv : (v : ℂ) * w * v = 1 := by
      rw [mul_right_comm,hv,neg_mul,hw,neg_neg]
    simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc,Category.id_comp,
      reassoc_of% cancel, MonoidalLinear.smul_whiskerRight,id_whiskerRight,Linear.smul_comp,
      Linear.comp_smul,vv,hw,whiskerLeft_comp,whiskerLeft_inv_hom_assoc,whiskerLeft_inv_hom]
    try simp only [sign,BoolSign.oriented,ite_true,Bool.false_eq_true,ite_false,Units.val_neg,Units.val_one,
      one_smul,neg_one_smul,neg_neg]
    try rw [associator_inv_naturality_right_assoc f Y (β_ X Z).hom,
      whisker_exchange_assoc,associator_naturality_right]
    first | monoidal | congr 1; monoidal

end CatLib.Fermionic.Zest
