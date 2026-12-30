/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:49:27 +08:00
-/
module

public import CatLib.FusionCategory.Center.CounitSection
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible

/-! # Nonvanishing of the unit block of the Drinfeld trace -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
  [IsFusionCategory k C] [Fintype (SimpleClass C)]

local notation "U" => (𝟙_ C)
local notation "A" => centralInductionObj k (𝟙_ C)
local notation "s" => endCounitSection k (𝟙_ C)
local notation "δ" => endCounit k (𝟙_ C)


/-- The projected Drinfeld trace is nonzero in every characteristic.
It closes the component of the universal family supported at the unit. -/
theorem endCounitSection_unit_trace_ne_zero :
    letI := RightRigidCategory.rightDual (U)
    (leftQuantumTrace ((s) ≫ centerDrinfeld (A) ≫ (doubleDual C).map (δ))).asHom ≠ 0 := by
  let := RightRigidCategory.rightDual (U)
  rw [endCounit_trace_block, endCounitSection, Equiv.apply_symm_apply]
  let Y := (U)ᘁ
  let e : Y ≅ (U) := rightDualIso (RightRigidCategory.rightDual (U)).exact exactPairingUnit
  have hm : (unitFamily k (U)).app Y =
      (U) ◁ e.hom ≫ (ρ_ (U)).hom ≫ (λ_ (U)).inv ≫ e.inv ▷ (U) := by
    apply (cancel_mono (e.hom ▷ (U))).mp
    have h := (unitFamily k (U)).naturality e.hom
    change (U) ◁ e.hom ≫ _ = _ ≫ e.hom ▷ (U) at h
    rw [← h, unitFamily_app_unit]
    simp
  rw [hm]
  obtain ⟨ev,co⟩ := (isTensorInvertible_unit (C := C)).pairing_isIso ((U)ᘁ)
  let : Simple (U) := FusionCategory.simpleUnit k
  exact (isIso_iff_nonzero _).mp inferInstance

end CatLib.FusionCenter
