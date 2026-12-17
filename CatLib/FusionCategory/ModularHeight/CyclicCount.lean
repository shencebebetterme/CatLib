/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:00:42 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.CyclicClasses
public import CatLib.FusionCategory.Witt.Presentation

/-! # Order and number of the invertible constituents of the second local branch -/

@[expose] public section
noncomputable section
namespace CatLib.CyclicMetric
open CategoryTheory MonoidalCategory AbelianThreeCocycle FusionCenter Limits ModularHeight
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3200
set_option maxHeartbeats 1800000

variable (N : ℕ) [NeZero N]
local notation "Rg" => Mon.X (regular N)
local notation "D" => LocalModules Rg
attribute [local instance] braidedFusion commutative Abelian.hasFiniteBiproducts localFusion

abbrev model : Witt.Model ℂ := Witt.ofCategory ℂ (Ambient N) (nondegenerate N)
abbrev ribbon : RibbonStructure (model N).C := RibbonModel.ribbon (cocycle N)

theorem secondOrder : orderOf (generator N ^ 2) = 2 := by
  rw [orderOf_pow_of_dvd (by decide) (by rw [generator_order]; decide), generator_order]

/-- The possible lifts of the i-th local line, read in the ambient skeleton. -/
abbrev Lifts (i : ℕ) := {g : (Skeleton (model N).C)ˣ //
  Occurs g ((fromSkeleton D).obj (generator N ^ i).val).obj.A}

def liftEquiv (i : ℕ) : Fiber N i ≃ Lifts N i := by
  refine Equiv.subtypeEquiv (degrees N).toEquiv ?_
  intro a
  let e : (fromSkeleton D).obj (generator N ^ i).val ≅ branch N i :=
    (fromSkeleton D).mapIso (eqToIso (generator_pow N i)) ≪≫ fromSkeletonToSkeletonIso _
  let Y := ((fromSkeleton D).obj (generator N ^ i).val).obj.A
  have dim : Module.finrank ℂ ((fromSkeleton (Ambient N)).obj (degrees N a).val ⟶ Y) =
      if a / label N i ∈ L N then 1 else 0 :=
    (Linear.homCongr ℂ (degreeIso N a) ((LocalModules.forget Rg).mapIso e)).finrank_eq.trans
      (branch_multiplicity N i a)
  change a / label N i ∈ L N ↔ Occurs (degrees N a) Y
  unfold Occurs
  rw [← Module.finrank_pos_iff_exists_ne_zero (R := ℂ), dim]
  by_cases ha : a / label N i ∈ L N <;> simp [ha]

def counting : Lifts N 2 ≃ Fin N := (liftEquiv N 2).symm.trans (fiberFin N 2)

theorem liftOrder {r : ℕ} (h : N = 2^r) (g : Lifts N 2) : orderOf g.val = 2*N := by
  obtain ⟨a,rfl⟩ := (liftEquiv N 2).surjective g
  exact ((degrees N).orderOf_eq a.val).trans (second_order N h a)

theorem squareOrder {r : ℕ} (h : N = 2^r) (g : Lifts N 2) : orderOf (g.val ^ 2) = N := by
  obtain ⟨a,rfl⟩ := (liftEquiv N 2).surjective g
  change orderOf (degrees N a.val ^ 2) = _
  rw [← map_pow, MulEquiv.orderOf_eq]
  exact square_order N h a

end CatLib.CyclicMetric
