/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 10:45:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiskInertia
public import CatLib.FusionCategory.Center.Trace

/-! # Invariance of separate columns under both endpoint motions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
    (t : BraidingTwist C) {A B D E A' B' D' E' : C}
    (a : A ⟶ A') (b : B ⟶ B') (d : D ⟶ D') (e : E ⟶ E')

theorem natural_twist (x : A ⟶ B) : x ≫ t.θ.hom.app B = t.θ.hom.app A ≫ x :=
  t.θ.hom.naturality x

theorem middle_natural :
    middle t A B D E ≫ (((a ⊗ₘ b) ⊗ₘ d) ⊗ₘ e) =
      (((a ⊗ₘ b) ⊗ₘ d) ⊗ₘ e) ≫ middle t A' B' D' E' := by
  rw [middle,middle,whiskerRight_comp_tensorHom,tensorHom_comp_whiskerRight,
    Category.assoc,Category.assoc,← associator_inv_naturality,
    whiskerLeft_comp_tensorHom_assoc,associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc,natural_twist]

theorem first_natural :
    first t A B D E ≫ (((a ⊗ₘ b) ⊗ₘ d) ⊗ₘ e) =
      (((a ⊗ₘ b) ⊗ₘ d) ⊗ₘ e) ≫ first t A' B' D' E' := by
  rw [first,first,Category.assoc,Category.assoc,← associator_inv_naturality,
    whiskerRight_comp_tensorHom_assoc,associator_naturality_assoc,
    tensorHom_comp_whiskerRight_assoc,natural_twist]

instance (A B D E : C) : IsIso (middle t A B D E) := by unfold middle; infer_instance
instance (A B D E : C) : IsIso (first t A B D E) := by unfold first; infer_instance

open Hochschild
variable (v : 𝟙_ C ⟶ A) (w : 𝟙_ C ⟶ B) (y : 𝟙_ C ⟶ D) (z : 𝟙_ C ⟶ E)

theorem invariant_twist : v ≫ t.θ.hom.app A = v := by
  rw [natural_twist,FusionCenter.twist_tensorUnit,Category.id_comp]

theorem middle_fixed : pair (pair (pair v w) y) z ≫ middle t A B D E =
    pair (pair (pair v w) y) z := by
  rw [middle,pair_left,pair_assoc_assoc,pair_right_assoc,invariant_twist,pair_assoc_inv]

theorem first_fixed : pair (pair (pair v w) y) z ≫ first t A B D E =
    pair (pair (pair v w) y) z := by
  rw [first,pair_assoc_assoc,pair_left_assoc,invariant_twist,pair_assoc_inv (pair v w) y z]

end CatLib.Frobenius.Disk
