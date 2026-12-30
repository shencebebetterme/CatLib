/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:34:19 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.CategoryTheory.Monoidal.Centralizer.Properties
public import CatLib.CategoryTheory.Monoidal.InversePairing

/-! # Tensor-invertible classes centralizing an object

The centralizer on the group of lines makes sense before any
semisimplicity or finiteness hypothesis. For an algebra this controls
which induced lines are local.
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedBraiding
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

def centralizingUnits (A : C) : Subgroup (Skeleton C)ˣ where
  carrier := {x | Centralizes (rep x) A}
  one_mem' := (Centralizes.unit_left A).of_iso_left (fromSkeletonToSkeletonIso _).symm
  mul_mem' {x y} h t :=
    ((show Centralizes (rep x) A from h).tensor_left t).of_iso_left (pair x y)
  inv_mem' {x} h := by
    let u : rep (1 : (Skeleton C)ˣ) ≅ 𝟙_ C := fromSkeletonToSkeletonIso _
    let f := pair x x⁻¹ ≪≫ eqToIso (congrArg rep (mul_inv_cancel x)) ≪≫ u
    let g := pair x⁻¹ x ≪≫ eqToIso (congrArg rep (inv_mul_cancel x)) ≪≫ u
    obtain ⟨p,_,_⟩ := exactPairing_of_tensorIso f.symm g
    exact (show Centralizes (rep x) A from h).dual_left

theorem mem_centralizingUnits (A : C) (x : (Skeleton C)ˣ) :
    x ∈ centralizingUnits A ↔ Centralizes (rep x) A := Iff.rfl

theorem centralizingUnits_mono {A B : C} (i : Retract A B) :
    centralizingUnits B ≤ centralizingUnits A :=
  fun _ h => ((show Centralizes _ B from h).symm.of_retract i).symm

end CatLib.PointedBraiding
