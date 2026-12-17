/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:51:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ThreeMarks

/-! # The actual diagonal representation on the twist quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Sphere
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid
open DualBlock FullFiber BraidPadding FusionCenter groupCohomology
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    (r : RibbonStructure M) {n : ℕ} (w : Fin n → SimpleClass M)
local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)
local notation "N" => ribbonTwistLevel r

theorem diagonal_period (b : stabilizer w) (h : DiskTwist b.val) :
    firstAction Q w (b ^ N) = 1 := by
  have h₁ : firstAction F w (b ^ N) = 1 := colored_twist_period r F w (𝟙_ M) b h
  have h₂ : firstAction F w (b ^ N)⁻¹ = 1 := by
    rw [← one_mul (firstAction F w _),← h₁,← map_mul,mul_inv_cancel,map_one,h₁]
  apply LinearMap.ext
  intro v
  apply (diskEnd M w).injective
  rw [diskEnd_action,Module.End.one_apply]
  apply LinearMap.ext
  intro x
  change firstAction F w (b ^ N) (diskEnd M w v (firstAction F w (b ^ N)⁻¹ x)) = _
  rw [h₁,h₂]
  rfl

include r in
theorem diagonal_outer (b : stabilizer w) (h : OuterTwist b.val) :
    firstAction Q w b = 1 :=
  colored_outer (reverseProductTwist ℂ M r) (product_slides ℂ M r) Q
    (reverseProductTwist_colors ℂ M r) w b h

/-- The action on the invariant tensors of the diagonal word, factoring
through the colored disk quotient by the outer and torsion relations. -/
def onDiagonal : Representation ℂ (Colored N w) (space Q w) :=
  QuotientGroup.lift _ (firstAction Q w)
    (lift_condition N _ _ (diagonal_period M r w) (diagonal_outer M r w))

def coefficients : Rep.{0} ℂ (Colored N w) := Rep.of (onDiagonal M r w).dual

theorem dual_action (b : stabilizer w) (x : Module.End ℂ (space F w)) :
    dualDisk M w ((blockEquiv (firstAction F w) b).conj x) =
      (coefficients M r w).ρ (projection N (stabilizer w) b) (dualDisk M w x) :=
  dualDisk_action M w b x

/-- Equation (4.2) in the algebraic disk presentation, with individual
frame rotations removed. -/
def HighVanishing : Prop :=
  ∃ m : ℕ, ∀ (n : ℕ) (w : Fin n → SimpleClass M),
    (∀ i, m ≤ content w i) → Subsingleton (H1 (coefficients M r w))

end CatLib.Frobenius.Sphere
