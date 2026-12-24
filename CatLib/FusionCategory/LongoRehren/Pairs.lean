/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:27:04 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Conjugate
public import CatLib.CategoryTheory.Dagger.Deligne.Pairs

/-! # Conjugate pairs of morphisms

Write `box f g` for `f ⊠ g̅` and `paired f` for `f ⊠ f̅`. The
latter preserves composition, tensor products and daggers.
-/

@[expose] public section
noncomputable section
namespace CatLib.LongoRehren
open CategoryTheory Category MonoidalCategory Limits
open CStarCategory UnitaryMonoidalCategory CatLib.Unitary
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 850000
variable {C : Type*} [Category* C] [UnitaryFusionCategory C]

abbrev Pairs (C : Type*) [Category* C] := LinearTensorProduct ℂ C (Conjugate C)

def line (X : C) : Pairs C := ⟨X,bar X⟩

variable {X Y Z W : C}

def box (f g : X ⟶ Y) : line X ⟶ line Y := LinearTensorProduct.pure f (barMap g)

def paired (f : X ⟶ Y) := box f f

theorem box_smul (z : ℂ) (f g : X ⟶ Y) : box (z • f) g = z • box f g :=
  (TensorProduct.smul_tmul' (R := ℂ) z f (barMap g)).symm

theorem box_smul_right (z : ℂ) (f g : X ⟶ Y) : box f (z • g) = star z • box f g := by
  rw [box,bar_smul z g]
  exact TensorProduct.tmul_smul (R := ℂ) (star z) f (barMap g)

theorem box_sum {I : Type*} [Fintype I] (f : I → (X ⟶ Y)) (g : X ⟶ Y) :
    box (∑ i, f i) g = ∑ i, box (f i) g :=
  TensorProduct.sum_tmul _ _ _

theorem box_sum_right {I : Type*} [Fintype I] (f : X ⟶ Y) (g : I → (X ⟶ Y)) :
    box f (∑ i, g i) = ∑ i, box f (g i) :=
  TensorProduct.tmul_sum _ _ _

theorem paired_smul (z : ℂ) (f : X ⟶ Y) : paired (z • f) = (z * star z) • paired f := by
  rw [paired,box_smul,box_smul_right,mul_smul,paired]

theorem paired_zero (X Y : C) : paired (0 : X ⟶ Y) = 0 :=
  TensorProduct.zero_tmul _ _

theorem paired_id (X : C) : paired (𝟙 X) = 𝟙 (line X) := rfl

theorem paired_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    paired f ≫ paired g = paired (f ≫ g) := rfl

theorem paired_dagger (f : X ⟶ Y) : dagger (paired f) = paired (dagger f) := rfl

theorem paired_tensor (f : X ⟶ Y) (g : Z ⟶ W) :
    paired f ⊗ₘ paired g = paired (f ⊗ₘ g) := rfl

theorem paired_left (Z : C) (f : X ⟶ Y) : line Z ◁ paired f = paired (Z ◁ f) := by
  rw [← id_tensorHom,← paired_id,paired_tensor,id_tensorHom]

theorem paired_right (f : X ⟶ Y) (Z : C) : paired f ▷ line Z = paired (f ▷ Z) := by
  rw [← tensorHom_id,← paired_id,paired_tensor,tensorHom_id]

theorem paired_assoc (X Y Z : C) :
    (α_ (line X) (line Y) (line Z)).hom = paired (α_ X Y Z).hom := rfl

theorem paired_assoc_inv (X Y Z : C) :
    (α_ (line X) (line Y) (line Z)).inv = paired (α_ X Y Z).inv := rfl

theorem paired_unit_left (X : C) :
    (λ_ (line X)).hom = paired (λ_ X).hom := rfl

theorem paired_unit_right (X : C) :
    (ρ_ (line X)).hom = paired (ρ_ X).hom := rfl

theorem paired_unit_left_inv (X : C) :
    (λ_ (line X)).inv = paired (λ_ X).inv := rfl

theorem paired_unit_right_inv (X : C) :
    (ρ_ (line X)).inv = paired (ρ_ X).inv := rfl

end CatLib.LongoRehren
