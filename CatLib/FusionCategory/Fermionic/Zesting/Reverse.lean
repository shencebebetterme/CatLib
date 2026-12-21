/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:17:12 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Pentagon

/-! # The second hexagon for zesting -/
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

theorem reverse (hv : (v : ℂ) * v = -(w : ℂ)) (hw : (w : ℂ) * w = -1)
    (a b c : Bool) (X Y Z : C) :
    (assoc f w a b c X Y Z).inv ≫
      (crossing f v (a ^^ b) c (tensor f a b X Y) Z).hom ≫
      (assoc f w c a b Z X Y).inv =
    pair f a (b ^^ c) (𝟙 X) (crossing f v b c Y Z).hom ≫
      eqToHom (congrArg (fun g => tensor f a g X (tensor f c b Z Y)) (Bool.xor_comm b c)) ≫
      (assoc f w a c b X Z Y).inv ≫
      pair f (a ^^ c) b (crossing f v a c X Z).hom (𝟙 Y) ≫
      eqToHom (congrArg (fun g => tensor f g b (tensor f c a Z X) Y) (Bool.xor_comm a c)) := by
  cases a <;> cases b <;> cases c <;>
    dsimp only [z00,z01,z10,z11,tensor] <;>
    simp only [eqToHom_refl,Category.comp_id,pair,assoc,crossing,scale,reassociate,slide,
      Iso.trans_inv,Iso.symm_inv,whiskerLeftIso_inv,whiskerRightIso_inv,whiskerLeftIso_hom,
      tensorHom_id,id_tensorHom,braiding_tensor_left_hom,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul,Linear.smul_comp,smul_smul]
  all_goals try solve | monoidal | congr 1; monoidal
  all_goals
    have vv : (v : ℂ) * (w : ℂ)⁻¹ * v = -1 := by
      rw [mul_right_comm,hv,neg_mul,mul_inv_cancel₀ w.ne_zero]
    have ww : (w : ℂ)⁻¹ * (w : ℂ)⁻¹ = -1 := by rw [← mul_inv,hw,inv_neg,inv_one]
    simp only [Category.assoc,Iso.hom_inv_id_assoc,Iso.inv_hom_id_assoc,Category.id_comp,
      hom_inv_whiskerRight_assoc,whiskerLeft_comp,Units.val_inv_eq_inv_val,vv,ww]
    try rw [associator_inv_naturality_right_assoc X f (β_ Y Z).hom,
      whisker_exchange_assoc,associator_naturality_right_assoc]
    first | monoidal | congr 1; monoidal

end CatLib.Fermionic.Zest