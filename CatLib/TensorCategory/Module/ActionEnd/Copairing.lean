/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 15:36:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.TensorProjections

/-! # The monodromy copairing of the adjoint algebra -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

section
omit [RigidCategory C]
variable [BraidedCategory C]
open BraidedCategory

def cross (U Y V : C) : U ⊗ Y ⊗ V ⟶ U ⊗ Y ⊗ V :=
  (α_ U Y V).inv ≫ (((β_ U Y).hom ≫ (β_ Y U).hom) ⊗ₘ 𝟙 V) ≫ (α_ U Y V).hom

theorem cross_natural {U Y V U' Y' V' : C} (u : U ⟶ U') (g : Y ⟶ Y') (v : V ⟶ V') :
    (u ⊗ₘ g ⊗ₘ v) ≫ cross U' Y' V' = cross U Y V ≫ (u ⊗ₘ g ⊗ₘ v) := by
  unfold cross
  rw [associator_inv_naturality_assoc,assoc,assoc,← associator_naturality,
    tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,comp_id,id_comp,
    braiding_naturality_assoc,braiding_naturality,assoc]

def middle (X U Y V : C) : (X ⊗ U) ⊗ Y ⊗ V ⟶ (X ⊗ U) ⊗ Y ⊗ V :=
  (α_ X U _).hom ≫ (𝟙 X ⊗ₘ cross U Y V) ≫ (α_ X U _).inv

theorem middle_natural {X U Y V X' U' Y' V' : C}
    (f : X ⟶ X') (u : U ⟶ U') (g : Y ⟶ Y') (v : V ⟶ V') :
    ((f ⊗ₘ u) ⊗ₘ (g ⊗ₘ v)) ≫ middle X' U' Y' V' =
      middle X U Y V ≫ ((f ⊗ₘ u) ⊗ₘ (g ⊗ₘ v)) := by
  unfold middle
  rw [associator_naturality_assoc,assoc,assoc,← associator_inv_naturality,
    tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,comp_id,id_comp,cross_natural]

end

variable [BraidedCategory C]

/-- The double projection of Q in §7.3. -/
def link (X Y : C) : 𝟙_ C ⟶ (X ⊗ (Xᘁ)) ⊗ Y ⊗ (Yᘁ) :=
  (λ_ (𝟙_ C)).inv ≫ (η_ X (Xᘁ) ⊗ₘ η_ Y (Yᘁ)) ≫ middle X (Xᘁ) Y (Yᘁ)

theorem link_left {X Z : C} (f : X ⟶ Z) (Y : C) :
    link X Y ≫ (f ▷ (Xᘁ)) ▷ (Y ⊗ (Yᘁ)) =
      link Z Y ≫ (Z ◁ (fᘁ)) ▷ (Y ⊗ (Yᘁ)) := by
  have l := middle_natural f (𝟙 (Xᘁ)) (𝟙 Y) (𝟙 (Yᘁ))
  have r := middle_natural (𝟙 Z) (fᘁ) (𝟙 Y) (𝟙 (Yᘁ))
  unfold link
  simp only [assoc]
  simp only [id_tensorHom,tensorHom_id,id_whiskerRight] at l r
  rw [← l,← r,← tensorHom_id (f ▷ (Xᘁ)),← tensorHom_id (Z ◁ (fᘁ)),
    tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,coevaluation_comp_rightAdjointMate]

theorem link_right (X : C) {Y Z : C} (f : Y ⟶ Z) :
    link X Y ≫ (X ⊗ (Xᘁ)) ◁ (f ▷ (Yᘁ)) =
      link X Z ≫ (X ⊗ (Xᘁ)) ◁ (Z ◁ (fᘁ)) := by
  have l := middle_natural (𝟙 X) (𝟙 (Xᘁ)) f (𝟙 (Yᘁ))
  have r := middle_natural (𝟙 X) (𝟙 (Xᘁ)) (𝟙 Z) (fᘁ)
  unfold link
  simp only [assoc]
  simp only [id_tensorHom,tensorHom_id,id_whiskerRight] at l r
  rw [← l,← r,← id_tensorHom (X ⊗ (Xᘁ)),← id_tensorHom (X ⊗ (Xᘁ)) (Z ◁ (fᘁ)),
    tensorHom_comp_tensorHom_assoc,tensorHom_comp_tensorHom_assoc,coevaluation_comp_rightAdjointMate]

variable {A : C} {π : ∀ X : C, A ⟶ X ⊗ (Xᘁ)} (h : Universal π)

def Universal.copairing (h : Universal π) : 𝟙_ C ⟶ A ⊗ A :=
  (h.pair link link_left link_right).choose

theorem Universal.copairing_spec (X Y : C) :
    h.copairing ≫ (π X ⊗ₘ π Y) = link X Y :=
  (h.pair link link_left link_right).choose_spec.1 X Y

theorem Universal.unique_copairing {q : 𝟙_ C ⟶ A ⊗ A}
    (e : ∀ X Y, q ≫ (π X ⊗ₘ π Y) = link X Y) : q = h.copairing :=
  (h.pair link link_left link_right).choose_spec.2 q e

end CatLib.AdjointEnd
