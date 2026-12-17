/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:38:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalDisk
public import CatLib.FusionCategory.Frobenius.TwistQuotient

/-! # The trace identification of the dual diagonal block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section Trace
open Module
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

def adjointPairing : End ℂ V →ₗ[ℂ] Dual ℂ (End ℂ V) :=
  (LinearMap.mul ℂ (End ℂ V)).compr₂ (LinearMap.trace ℂ V)

theorem adjointPairing_injective : Function.Injective (adjointPairing V) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  apply LinearMap.ext
  intro x
  change f x = 0
  by_contra hx
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  have e := LinearMap.congr_fun hf (φ.smulRight x)
  change LinearMap.trace ℂ V (f * φ.smulRight x) = 0 at e
  have h : f * φ.smulRight x = φ.smulRight (f x) := by
    apply LinearMap.ext
    intro v
    exact map_smul f (φ v) x
  rw [h,LinearMap.trace_smulRight,hφ] at e
  exact one_ne_zero e

def adjointDual : End ℂ V ≃ₗ[ℂ] Dual ℂ (End ℂ V) :=
  LinearEquiv.ofBijective (adjointPairing V) ⟨adjointPairing_injective V,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp (adjointPairing_injective V)⟩

theorem adjointDual_action {G : Type*} [Group G] (ρ : G →* End ℂ V)
    (g : G) (f z : End ℂ V) :
    adjointDual V ((blockEquiv ρ g).conj f) z =
      adjointDual V f ((blockEquiv ρ g⁻¹).conj z) := by
  change LinearMap.trace ℂ V (ρ g * (f * ρ g⁻¹) * z) =
    LinearMap.trace ℂ V (f * (ρ g⁻¹ * (z * ρ (g⁻¹)⁻¹)))
  rw [inv_inv,mul_assoc,LinearMap.trace_mul_comm]
  simp only [mul_assoc]

end Trace

namespace FullFiber
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid DualBlock
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)

def dualDisk : Module.End ℂ (space F w) ≃ₗ[ℂ] Module.Dual ℂ (space Q w) :=
  adjointDual _ ≪≫ₗ (diskEnd M w).dualMap

theorem dualDisk_action (b : stabilizer w) (z : Module.End ℂ (space F w)) :
    dualDisk M w ((blockEquiv (firstAction F w) b).conj z) =
      Representation.dual (firstAction Q w) b (dualDisk M w z) := by
  apply LinearMap.ext
  intro v
  change adjointDual _ _ (diskEnd M w v) =
    adjointDual _ z (diskEnd M w (firstAction Q w b⁻¹ v))
  rw [diskEnd_action,adjointDual_action]

end FullFiber
end CatLib.Frobenius
