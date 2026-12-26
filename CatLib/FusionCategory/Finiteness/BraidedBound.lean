/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:32:57 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.CenterRank
public import CatLib.FusionCategory.Finiteness.RankFiniteness
public import CatLib.FusionCategory.Sphericalization.CanonicalDimensions
public import CatLib.FusionCategory.Sphericalization.CanonicalRank

/-! # Rank bounds on braided fusion categories

Pass to the canonical sphericalization and take its modular Drinfeld center.
The resulting category has controlled rank and global FP dimension (2D)².
Taking square roots of the modular dimension candidates gives a finite set
of possibilities for D, uniformly in the object and morphism universes.

This finishes the dimension argument of quantum-topology R226 (4934c65)
for complex braided fusion categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
universe u v w
set_option backward.isDefEq.respectTransparency false

/-- The finite set of possible dimensions obtained from the modular bound. -/
def braidedFPDimCandidates (n : ℕ) : Set ℝ :=
  (fun x : ℝ => Real.sqrt x / 2) '' modularFPDimCandidates (braidedCenterRankBound (2 * n))

/-- A uniform bound independent of the category and the braiding. -/
def braidedFPDimBound (n : ℕ) : ℝ := sSup (braidedFPDimCandidates n)

theorem braidedFPDimCandidates_finite (n : ℕ) : (braidedFPDimCandidates n).Finite :=
  (modularFPDimCandidates_finite (fun m _ => rankSolutions_finite m)).image _

variable {n : ℕ}

section Single
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [BraidedCategory C]
  (hr : Nat.card (SimpleClass C) ≤ n)
include hr

private theorem center_dimension_candidate (p : PivotalStructure C) (hs : p.IsSpherical) :
    fusionGlobalFPDim (C := C) ℂ ^ 2 ∈ modularFPDimCandidates (braidedCenterRankBound n) := by
  let := BraidedFusionCategory.ofExisting ℂ C
  rw [← globalFPDim_center_of_fusion ℂ]
  exact modular_globalFPDim_mem_candidates (ribbonCenterOfSpherical ℂ p hs)
    (centerRibbon_isModular p hs) (rank_center_le_of_braided_spherical p hs hr)

set_option maxHeartbeats 800000 in
theorem braided_globalFPDim_mem_candidates :
    fusionGlobalFPDim (C := C) ℂ ∈ braidedFPDimCandidates n := by
  let := CanonicalCover.fusion ℂ C
  let := CanonicalCover.braiding (C := C) ℂ
  have h := center_dimension_candidate
    ((CanonicalCover.rank_le ℂ C).trans (Nat.mul_le_mul_left 2 hr))
    (CanonicalCover.pivotal ℂ) (CanonicalCover.pivotal_isSpherical ℂ)
  refine ⟨_,h,?_⟩
  dsimp only
  rw [Real.sqrt_sq (fusionGlobalFPDim_nonneg ℂ), CanonicalCover.globalFPDim_twice]
  ring

/-- Global FP dimension is bounded by rank for arbitrary complex braided fusion
categories, without a choice of twist, pivotal structure or integral dimensions. -/
theorem braided_globalFPDim_le_of_rank_le :
    fusionGlobalFPDim (C := C) ℂ ≤ braidedFPDimBound n :=
  le_csSup (braidedFPDimCandidates_finite n).bddAbove (braided_globalFPDim_mem_candidates hr)

end Single

theorem finite_braided_dimensions_of_rank_le {I : Type w} {C : I → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, FusionCategory ℂ (C i)] [∀ i, BraidedCategory (C i)]
    (hr : ∀ i, Nat.card (SimpleClass (C i)) ≤ n) :
    (Set.range fun i => fusionGlobalFPDim (C := C i) ℂ).Finite := by
  apply (braidedFPDimCandidates_finite n).subset
  rintro _ ⟨i,rfl⟩
  exact braided_globalFPDim_mem_candidates (hr i)

end CatLib
