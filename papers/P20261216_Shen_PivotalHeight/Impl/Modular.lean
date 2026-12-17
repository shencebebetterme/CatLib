/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.ModularHeight.Minimum

/-! # Theorem D, the modular criterion

The tensor product on all right modules uses the negative crossing.
An invertible class is a unit of the skeleton, and `row ℂ g` denotes
its simple class. The S-matrix uses the unnormalized ribbon trace.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight
open CategoryTheory ModularHeight
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
    (A : C) [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)
    (r : RibbonStructure C) (nd : IsMugerNondegenerate C)
    [Fintype (SimpleClass C)]

/-- The column vector `n` of multiplicities of the simple classes in `A`. -/
def multiplicityVector : SimpleClass C → ℂ :=
  fun i => Module.finrank ℂ (i.rep ⟶ A)

local notation "Sn" => Matrix.mulVec (RibbonStructure.sMatrix ℂ r) (multiplicityVector A)
include nd

/-- Theorem D. The extended-natural infimum includes the case of no
surviving invertible row, when both sides are infinite. -/
theorem theorem_D :
    letI := RightModules.negativeFusion ℂ A h
    letI := SimpleClass.fintype ℂ (RightModules A)
    (2 : ℕ∞) ^ pivotalHeight (RightModules A) =
      ⨅ g : (Skeleton C)ˣ, ⨅ _ : Sn (row ℂ g) ≠ 0, (orderOf (g ^ 2) : ℕ∞) :=
  two_pow_height A h r nd

/-- The minimum in Theorem D is attained at every finite height. -/
theorem theorem_D_isLeast (n : ℕ) :
    letI := RightModules.negativeFusion ℂ A h
    letI := SimpleClass.fintype ℂ (RightModules A)
    pivotalHeight (RightModules A) = n →
      IsLeast {m : ℕ | ∃ g : (Skeleton C)ˣ, Sn (row ℂ g) ≠ 0 ∧ orderOf (g ^ 2) = m} (2 ^ n) := by
  let := RightModules.negativeFusion ℂ A h
  let := SimpleClass.fintype ℂ (RightModules A)
  intro hn
  have e := pivotalHeight_min_order (RightModules A) hn
  rw [slopeOrders A h r nd] at e
  exact e

/-- The empty list of invertible rows detects failure of pivotality. -/
theorem theorem_D_infinite :
    letI := RightModules.negativeFusion ℂ A h
    letI := SimpleClass.fintype ℂ (RightModules A)
    pivotalHeight (RightModules A) = ⊤ ↔ ∀ g : (Skeleton C)ˣ, Sn (row ℂ g) = 0 :=
  height_eq_top_iff A h r nd

/-- A surviving invertible row of square one detects sphericality. -/
theorem theorem_D_spherical :
    letI := RightModules.negativeFusion ℂ A h
    AdmitsSphericalStructure (RightModules A) ↔
      ∃ g : (Skeleton C)ˣ, Sn (row ℂ g) ≠ 0 ∧ g ^ 2 = 1 := by
  let := RightModules.negativeFusion ℂ A h
  have e := Set.ext_iff.mp (slopeOrders A h r nd) 1
  change (∃ p : PivotalStructure (RightModules A), orderOf (pivotalSlope ℂ p) = 1) ↔
    ∃ g : (Skeleton C)ˣ, Sn (row ℂ g) ≠ 0 ∧ orderOf (g ^ 2) = 1 at e
  simp only [orderOf_eq_one_iff] at e
  rw [← e]
  exact exists_congr fun p => (isSpherical_iff_slope p).trans
    ⟨fun h => funext h, fun h i => congrFun h i⟩

end CatLib.PivotalHeight
