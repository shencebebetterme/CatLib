/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 05:23:15 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Zesting.Pentagon

/-! # Naturality of the homogeneous structure maps -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic.Zest
open CategoryTheory MonoidalCategory BraidedCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear ℂ C]

variable (f : C) (w : ℂˣ) {X Y Z U V W : C} (x : X ⟶ U) (y : Y ⟶ V) (z : Z ⟶ W)

theorem natural_crossing (a b : Bool) :
    pair f a b x y ≫ (crossing f w a b U V).hom =
      (crossing f w a b X Y).hom ≫ pair f b a y x := by
  cases a <;> cases b <;> simp only [pair,crossing,scale,Linear.smul_comp,Linear.comp_smul,
    whiskerLeftIso_hom,← whiskerLeft_comp,braiding_naturality]

omit [Preadditive C] [Linear ℂ C] in
theorem natural_slide :
    f ◁ (x ⊗ₘ (y ⊗ₘ z)) ≫ (slide f U V W).hom =
      (slide f X Y Z).hom ≫ (x ⊗ₘ f ◁ (y ⊗ₘ z)) := by
  simp only [slide,Iso.trans_hom,Iso.symm_hom,whiskerRightIso_hom,← id_tensorHom,← tensorHom_id,
    associator_inv_naturality_assoc,← associator_naturality,
    Category.assoc,tensorHom_comp_tensorHom_assoc,Category.id_comp,
    Category.comp_id,braiding_naturality]

omit [BraidedCategory C] [Preadditive C] [Linear ℂ C] in
theorem natural_reassociate :
    (f ◁ (x ⊗ₘ y) ⊗ₘ z) ≫ (reassociate f U V W).hom =
      (reassociate f X Y Z).hom ≫ f ◁ (x ⊗ₘ (y ⊗ₘ z)) := by
  simp only [reassociate,Iso.trans_hom,whiskerLeftIso_hom,← id_tensorHom,
    associator_naturality_assoc,Category.assoc,tensorHom_comp_tensorHom,associator_naturality]

theorem natural_assoc (a b c : Bool) :
    pair f (a ^^ b) c (pair f a b x y) z ≫ (assoc f w a b c U V W).hom =
      (assoc f w a b c X Y Z).hom ≫ pair f a (b ^^ c) x (pair f b c y z) := by
  cases a <;> cases b <;> cases c <;>
    dsimp only [z00,z01,z10,z11,assoc,pair,tensor] <;>
    simp only [scale,whiskerLeftIso_hom,Iso.trans_hom,Linear.smul_comp,Linear.comp_smul,
      associator_naturality,natural_reassociate,reassoc_of% natural_reassociate,Category.assoc,
      ← whiskerLeft_comp,natural_slide]
  rw [← Category.assoc,← whiskerLeft_comp,associator_naturality,whiskerLeft_comp,
    Category.assoc,natural_slide]

end CatLib.Fermionic.Zest