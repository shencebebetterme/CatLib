/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:59:27 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ScalarExtension
public import CatLib.CategoryTheory.Homological.Bar.ProjectiveBase
public import CatLib.CategoryTheory.Homological.Relative.Retracts

/-! # The ground-ring condition for bar resolutions

Over a projective algebra the condition that a module be projective
over the algebra is equivalent to two conditions. The action map
splits over the algebra and the module is projective over the ground ring.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
universe u
variable (k R : Type u) [CommRing k] [Ring R] [Algebra k R]
local notation "U" => ground k R

local notation "a₀" => adjunction k R

theorem preservesEpis : (U).PreservesEpimorphisms where
  preserves f h := by
    rw [ModuleCat.epi_iff_surjective] at h ⊢
    exact h

attribute [local instance] preservesEpis

theorem projective_iff [Module.Projective k R] (X : ModuleCat.{u} R) :
    Projective X ↔ IsSplitEpi ((a₀).counit.app X) ∧ Projective ((U).obj X) :=
  Bar.projective_iff_split (a₀) (fun Z _ => underlying_projective k R Z) X

theorem relative_iff [Module.Projective k R] (X : ModuleCat.{u} R) [Projective ((U).obj X)] :
    IsProjectiveRelativeTo (U) X ↔ Projective X := by
  rw [IsProjectiveRelativeTo.iff_split_counit (a₀), projective_iff k R, and_iff_left]
  infer_instance

/-- Projectivity over the base at the source suffices in every degree. -/
def ordinaryExt [Module.Projective k R] (X Y : ModuleCat.{u} R) (p : Projective ((U).obj X))
    (n : ℕ) : Bar.relativeExt (a₀) X k Y n ≃ₗ[k] Abelian.Ext.{u} X Y n :=
  Bar.ordinaryOfGround (a₀) (fun Z _ => underlying_projective k R Z) k X Y p n

end CatLib.ScalarExtension
