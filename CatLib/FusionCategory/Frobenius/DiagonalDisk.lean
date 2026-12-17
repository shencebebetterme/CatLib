/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 09:37:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExteriorBlock
public import CatLib.FusionCategory.Frobenius.HighAdjoint

/-! # The diagonal block and the adjoint representation

This proves the equivariance in (4.1) of Hexagon 2612.01644v2 for
the disk braid group preserving the colors. The same diagonal labels
occur in the Hochschild and interval comparisons.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FullFiber
open CategoryTheory MonoidalCategory Limits ArtinBraid DeligneTensorProduct ColoredBraid DualBlock
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts fusionProductCategory reverseProductBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option synthInstance.maxSize 4096

variable (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M] [Fintype (SimpleClass M)]
    {n : ℕ} (w : Fin n → SimpleClass M)

local notation "Q" => color ℂ (ofFusion ℂ M M)
local notation "F" => SimpleClass.rep (C := M)
local notation "R" => @BraidedFusionCategory.ofExisting ℂ _ M _ _ (reverseBraiding M)

/-- The disk block of the diagonal labels consists of all endomorphisms
of the invariant tensor space in the original category. -/
def diskEnd : space Q w ≃ₗ[ℂ] Module.End ℂ (space F w) :=
  (@DiskMap.columns M M _ _ _ R _ F (labels F) n w).symm ≪≫ₗ endEquiv F w

theorem diskEnd_action (b : stabilizer w) (v : space Q w) :
    diskEnd M w (firstAction Q w b v) =
      (blockEquiv (firstAction F w) b).conj (diskEnd M w v) := by
  let e : space F w ⊗[ℂ] space (labels F) w ≃ₗ[ℂ] space Q w :=
    @DiskMap.columns M M _ _ _ R _ F (labels F) n w
  obtain ⟨z,rfl⟩ := e.surjective v
  have h : e (TensorProduct.map (firstAction F w b) (secondAction F w b) z) =
      firstAction Q w b (e z) :=
    @DiskMap.columns_action M M _ _ _ R _ F (labels F) n w _ b z
  rw [← h]
  change endEquiv F w (e.symm (e _)) =
    (blockEquiv (firstAction F w) b).conj (endEquiv F w (e.symm (e z)))
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,endEquiv_action]

theorem diskEnd_trace (b : stabilizer w) :
    LinearMap.trace ℂ _ (firstAction Q w b) =
      LinearMap.trace ℂ _ (blockEquiv (firstAction F w) b).conj.toLinearMap := by
  have he : (diskEnd M w).conj (firstAction Q w b) =
      (blockEquiv (firstAction F w) b).conj.toLinearMap := by
    apply LinearMap.ext
    intro v
    obtain ⟨z,rfl⟩ := (diskEnd M w).surjective v
    simpa using diskEnd_action M w b z
  rw [← he,LinearMap.trace_conj']

theorem diagonal_characters_iff : HighPureCharacters Q ↔ HighAdjoint F := by
  unfold HighPureCharacters HighAdjoint
  have h := @diskEnd_trace M _ _ _
  simp only [firstAction] at h ⊢
  simp only [h]

theorem diagonal_spectrum_iff (r : RibbonStructure M) :
    HighPureCharacters Q ↔ SimpleSpectrum M :=
  (diagonal_characters_iff M).trans (adjoint_iff r)

end CatLib.Frobenius.FullFiber
