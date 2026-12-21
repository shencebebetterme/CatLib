/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:53:28 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.AdjointAction

/-! # Opening one strand of the monodromy copairing -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

open BraidedCategory
variable [BraidedCategory C]


def strand (X Y : C) : Y ⟶ (X ⊗ (Xᘁ)) ⊗ Y :=
  (λ_ Y).inv ≫ η_ X (Xᘁ) ▷ Y ≫ (α_ X (Xᘁ) Y).hom ≫
    X ◁ ((β_ (Xᘁ) Y).hom ≫ (β_ Y (Xᘁ)).hom) ≫ (α_ X (Xᘁ) Y).inv

theorem strand_link (X Y : C) :
    tensorRightHomEquiv (𝟙_ C) Y (Yᘁ) _ ((λ_ Y).hom ≫ strand X Y) ≫
      (α_ _ _ _).hom = link X Y := by
  simp only [tensorRightHomEquiv,Equiv.coe_fn_mk,strand,link,middle,cross,
    id_tensorHom,tensorHom_id]
  rw [MonoidalCategory.tensorHom_def']
  monoidal

omit [RigidCategory C] in
theorem move_cup {X D : C} (e : 𝟙_ C ⟶ X ⊗ D) (Y : C) :
    (ρ_ Y).inv ≫ Y ◁ e ≫ (α_ _ _ _).inv ≫ (β_ Y X).hom ▷ D ≫ (α_ _ _ _).hom ≫
      X ◁ (β_ Y D).hom ≫ (α_ _ _ _).inv = (λ_ Y).inv ≫ e ▷ Y := by
  rw [← braiding_tensor_right_hom,braiding_naturality_right,← assoc,rightUnitor_inv_braiding]

theorem strand_cross (X Y : C) :
    tensorRightHomEquiv Y X (Xᘁ) _ (β_ X Y).inv ≫ (α_ X Y (Xᘁ)).hom ≫
      X ◁ (β_ Y (Xᘁ)).hom ≫ (α_ _ _ _).inv = strand X Y := by
  have h := braiding_naturality_left (η_ X (Xᘁ)) Y
  rw [braiding_tensor_left_hom,braiding_tensorUnit_left] at h
  have g : (ρ_ Y).inv ≫ Y ◁ η_ X (Xᘁ) ≫ (α_ _ _ _).inv ≫ (β_ X Y).inv ▷ (Xᘁ) =
      (λ_ Y).inv ≫ η_ X (Xᘁ) ▷ Y ≫ (α_ _ _ _).hom ≫ X ◁ (β_ (Xᘁ) Y).hom ≫
        (α_ _ _ _).inv := by
    apply (cancel_epi (λ_ Y).hom).mp
    rw [Iso.hom_inv_id_assoc,← assoc,← assoc,← h]
    simp
  unfold strand
  rw [whiskerLeft_comp]
  slice_lhs 1 1 => rw [show tensorRightHomEquiv Y X (Xᘁ) _ (β_ X Y).inv = _ from g]
  simp

omit [RigidCategory C] in
def test {A W Y X : C} (f : W ⟶ A ⊗ Y) (a : A ⊗ X ⟶ X) : W ⊗ X ⟶ X ⊗ Y :=
  f ▷ X ≫ (α_ _ _ _).hom ≫ A ◁ (β_ Y X).hom ≫ (α_ _ _ _).inv ≫ a ▷ Y

theorem test_spec {A W Y X : C} (f : W ⟶ A ⊗ Y) (a : A ⊗ X ⟶ X) :
    tensorRightHomEquiv W X (Xᘁ) _ (test f a) ≫ (α_ X Y (Xᘁ)).hom ≫
      X ◁ (β_ Y (Xᘁ)).hom ≫ (α_ _ _ _).inv =
      f ≫ tensorRightHomEquiv A X (Xᘁ) _ a ▷ Y := by
  have aux {B D : C} (g : D ⟶ B) (p : B ⊗ X ⟶ X ⊗ Y) :
      tensorRightHomEquiv D X (Xᘁ) _ (g ▷ X ≫ p) = g ≫ tensorRightHomEquiv B X (Xᘁ) _ p := by
    apply (tensorRightHomEquiv _ X (Xᘁ) _).symm.injective
    rw [tensorRightHomEquiv_symm_naturality,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [test,aux,assoc]
  congr 1
  calc
    _ = A ◁ ((ρ_ Y).inv ≫ Y ◁ η_ X (Xᘁ) ≫ (α_ _ _ _).inv ≫
        (β_ Y X).hom ▷ (Xᘁ) ≫ (α_ _ _ _).hom ≫ X ◁ (β_ Y (Xᘁ)).hom ≫
        (α_ _ _ _).inv) ≫ (α_ _ _ _).inv ≫ (α_ _ _ _).inv ▷ Y ≫ (a ▷ (Xᘁ)) ▷ Y := by
      simp only [tensorRightHomEquiv,Equiv.coe_fn_mk,comp_whiskerRight,assoc]
      rw [associator_naturality_left_assoc,← whisker_exchange_assoc,
        associator_inv_naturality_left]
      monoidal
    _ = _ := by
      rw [move_cup]
      simp only [tensorRightHomEquiv,Equiv.coe_fn_mk]
      monoidal


theorem test_iff {A W Y X : C} (f g : W ⟶ A ⊗ Y) (a : A ⊗ X ⟶ X) :
    test f a = test g a ↔ f ≫ tensorRightHomEquiv A X (Xᘁ) _ a ▷ Y =
      g ≫ tensorRightHomEquiv A X (Xᘁ) _ a ▷ Y := by
  rw [← test_spec,← test_spec,cancel_mono,Equiv.apply_eq_iff_eq]

end CatLib.AdjointEnd
