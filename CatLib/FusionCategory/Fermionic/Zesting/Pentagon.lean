/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:13:21 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Raw

/-! # The fermionic pentagon -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

set_option maxHeartbeats 8000000
set_option maxRecDepth 5000

theorem z00 : (false ^^ false) = false := rfl
theorem z01 : (false ^^ true) = true := rfl
theorem z10 : (true ^^ false) = true := rfl
theorem z11 : (true ^^ true) = false := rfl

theorem pentagon (f : C) (w : ℂˣ)
    (hf : (β_ f f).hom = (-1 : ℂ) • 𝟙 _) (hw : (w : ℂ) * w = -1)
    (a b c d : Bool) (W X Y Z : C) :
    pair f (a ^^ b ^^ c) d (assoc f w a b c W X Y).hom (𝟙 Z) ≫
      eqToHom (congrArg (fun g => tensor f g d (tensor f a (b ^^ c) W (tensor f b c X Y)) Z)
        (show (a ^^ b ^^ c) = (a ^^ (b ^^ c)) by decide +revert)) ≫
      (assoc f w a (b ^^ c) d W (tensor f b c X Y) Z).hom ≫
      pair f a (b ^^ c ^^ d) (𝟙 W) (assoc f w b c d X Y Z).hom ≫
      eqToHom (congrArg (fun g => tensor f a g W (tensor f b (c ^^ d) X (tensor f c d Y Z)))
        (show (b ^^ c ^^ d) = (b ^^ (c ^^ d)) by decide +revert)) =
    (assoc f w (a ^^ b) c d (tensor f a b W X) Y Z).hom ≫
      (assoc f w a b (c ^^ d) W X (tensor f c d Y Z)).hom := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    dsimp only [z00,z01,z10,z11,tensor] <;>
    simp only [eqToHom_refl,Category.comp_id, pair, assoc, scale, reassociate, slide,
    Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    tensorHom_id, id_tensorHom,
    braiding_tensor_right_hom,hf,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul,Linear.smul_comp,smul_smul,hw,id_whiskerRight,Category.id_comp]
  all_goals first | monoidal | (congr 1; monoidal)

end CatLib.Fermionic.Zest