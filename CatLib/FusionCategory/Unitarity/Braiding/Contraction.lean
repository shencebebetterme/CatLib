/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:01:51 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Braiding.Cup

/-! # The norm comparison obtained by closing the last strand -/
@[expose] public section
noncomputable section
open CategoryTheory Category MonoidalCategory
namespace CatLib.Unitary
open CStarCategory UnitaryMonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]
namespace Crossing
variable {V X Y : C} (c : HalfBraiding V)

variable {E : C} (u : 𝟙_ C ⟶ Y ⊗ E)

theorem tensor_square {a : ℝ}
    (h : bend u (c.β Y).hom ≫ dagger (bend u (c.β Y).hom) = (a : ℂ) • 𝟙 _) (X : C) :
    let w := bend u ((α_ V X Y).hom ≫ (c.β (X ⊗ Y)).hom)
    w ≫ dagger w = (a : ℂ) • square c X := by
  dsimp only
  rw [tensor_bend]
  have i : dagger (α_ X Y V).inv = (α_ X Y V).hom := (associator_unitary _ _ _).symm
  have j : dagger (α_ X (Y ⊗ V) E).inv = (α_ X (Y ⊗ V) E).hom := (associator_unitary _ _ _).symm
  simp only [DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,i,j,
    Category.assoc,← comp_whiskerRight_assoc,Iso.inv_hom_id,id_whiskerRight,id_comp,
    Iso.inv_hom_id_assoc,← whiskerLeft_comp_assoc,h,MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id,Linear.smul_comp,Linear.comp_smul,square]

theorem contraction [Simple V] {d : ℝ} (hd : 0 ≤ d) (t : u ≫ dagger u = (d : ℂ) • 𝟙 _) :
    ∃ a : ℝ, a ≤ d ∧
      bend u (c.β Y).hom ≫ dagger (bend u (c.β Y).hom) = (a : ℂ) • 𝟙 _ := by
  obtain ⟨a,ha,h⟩ := simple_square (bend u (c.β Y).hom)
  obtain ⟨X,m,b⟩ := maximum c
  let M := norm (square c X)
  let f := (α_ V X Y).hom ≫ (c.β (X ⊗ Y)).hom
  have k : Positive ((M : ℂ) • 𝟙 _ - f ≫ dagger f) := by
    have v := (b (X ⊗ Y)).sandwich (α_ V X Y).hom
    rw [associator_unitary,Preadditive.sub_comp,Preadditive.comp_sub,Linear.smul_comp,id_comp,
      Linear.comp_smul,Iso.hom_inv_id] at v
    simpa only [M,f,DaggerCategory.dagger_comp,show dagger (α_ V X Y).hom = _ from
      associator_unitary V X Y,Category.assoc,square] using v
  have r := (order_bound (positive_square (bend u f)) _ (mul_nonneg m.le hd)).mpr
    (close_bound u t k)
  have w : bend u f ≫ dagger (bend u f) = (a : ℂ) • square c X := tensor_square c u h X
  rw [w] at r
  have s : norm ((a : ℂ) • square c X) = a * M := by
    let := homNorm (V ⊗ X) (V ⊗ X)
    have l := (normCore (V ⊗ X) (V ⊗ X)).norm_smul (a : ℂ) (square c X)
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using l
  rw [s,mul_comm a] at r
  exact ⟨a,le_of_mul_le_mul_left r m,h⟩

end Crossing

end CatLib.Unitary
