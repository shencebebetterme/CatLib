/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:54:41 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.PivotEquiv

/-! # Testing cancellation on prescribed direct summands -/

@[expose] public section
noncomputable section
namespace CatLib.ModularHeight
open CategoryTheory MonoidalCategory Limits TensorIdentityAut
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] (r : RibbonStructure C)
    (s : TensorIdentityAut C) {A : C}

theorem cancels_iff_blocks {I : Type*} [Fintype I] (B : I → C) (a : I → ℂˣ)
    (e : A ≅ ⨁ B) (twist : ∀ i, (show B i ⟶ B i from r.θ.hom.app (B i)) =
      ((a i : ℂ)⁻¹) • 𝟙 (B i)) :
    s.app A ≫ r.θ.hom.app A = 𝟙 A ↔ ∀ i, s.app (B i) = (a i : ℂ) • 𝟙 (B i) := by
  let t (Y : C) : Y ⟶ Y := r.θ.hom.app Y
  have nt {Y Z : C} (f : Y ⟶ Z) : f ≫ t Z = t Y ≫ f := r.θ.hom.naturality f
  have test (i : I) : s.app (B i) ≫ t (B i) = 𝟙 (B i) ↔
      s.app (B i) = (a i : ℂ) • 𝟙 (B i) := by
    rw [show t (B i) = _ from twist i, Linear.comp_smul, Category.comp_id]
    exact inv_smul_eq_iff₀ (Units.ne_zero _)
  suffices s.app A ≫ t A = 𝟙 A ↔ ∀ i, s.app (B i) ≫ t (B i) = 𝟙 _ by
    exact this.trans (forall_congr' test)
  have nat (i : I) : (biproduct.ι B i ≫ e.inv) ≫ s.app A ≫ t A =
      (s.app (B i) ≫ t (B i)) ≫ biproduct.ι B i ≫ e.inv := by
    rw [← Category.assoc, s.naturality, Category.assoc, nt, Category.assoc]
  constructor
  · intro h i
    apply (cancel_mono (biproduct.ι B i ≫ e.inv)).mp
    rw [← nat, h, Category.comp_id, Category.id_comp]
  · intro h
    apply (cancel_epi e.inv).mp
    apply biproduct.hom_ext'
    intro i
    rw [← Category.assoc, nat, h, Category.id_comp, Category.comp_id]

end CatLib.ModularHeight
