/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:39:28 +08:00
-/
module

public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Dimension.FPCharacter

/-! # Small central simples restrict simply across a dimension gap -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Restriction
open CategoryTheory MonoidalCategory
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C := Center C) ℂ

/-- If a simple summand of the induced unit acts on a central simple with
a fixed channel, its dimension is at most the square of that simple's dimension. -/
theorem fixed_channel_bound {D : Type*} [Category* D] [FusionCategory ℂ D]
    [Fintype (SimpleClass D)] (b j : SimpleClass D) (h : fusionMultiplicity ℂ b.rep j.rep b.rep ≠ 0) :
    fusionFPDim ℂ j.rep ≤ fusionFPDim ℂ b.rep ^ 2 := by
  let d := fusionDualClass ℂ b
  have e : fusionMultiplicity ℂ b.rep j.rep b.rep = fusionMultiplicity ℂ d.rep b.rep j.rep := by
    apply Nat.cast_injective (R := ℤ)
    exact (congrArg (fun M : Matrix (SimpleClass D) (SimpleClass D) ℤ => M j b) (simpleFusionMatrix_dual ℂ b)).symm
  rw [e] at h
  let m (i : SimpleClass D) := Module.finrank ℂ (i.rep ⟶ d.rep ⊗ b.rep)
  have pos : (1 : ℝ) ≤ m j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  calc
    _ ≤ m j * fusionFPDim ℂ j.rep :=
      le_mul_of_one_le_left (fusionFPDim_rep_pos ℂ j).le pos
    _ ≤ ∑ i : SimpleClass D, (m i : ℝ) * fusionFPDim ℂ i.rep :=
      Finset.single_le_sum (f := fun i : SimpleClass D => (m i : ℝ) * fusionFPDim ℂ i.rep)
        (fun i _ => mul_nonneg (by positivity) (fusionFPDim_rep_pos ℂ i).le) (Finset.mem_univ _)
    _ = fusionFPDim ℂ b.rep ^ 2 := by
      unfold m
      rw [← fusionFPDim_sum_simples,fusionFPDim_tensor,
        fusionFPDim_iso ℂ (fusionDualClassRepIso ℂ b),fusionFPDim_dual_rep,sq]

/-- Below the square root of the first nontrivial dimension in the induced
unit, the restriction has a single summand with multiplicity one. -/
theorem norm_one_of_gap (b : L)
    (gap : ∀ j : L, j ≠ u → vacuum j ≠ 0 → fusionFPDim ℂ b.rep ^ 2 < fusionFPDim ℂ j.rep) :
    ∑ i, coeff b i * coeff b i = 1 := by
  let : FusionCategory ℂ (Center C) := FusionCategory.ofExisting ℂ _
  rw [gram_eq_fusion,Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · rw [vacuum_unit,one_mul]
    apply Nat.cast_injective (R := ℤ)
    change simpleFusionMatrix ℂ b b u = _
    rw [simpleFusionMatrix_unitColumn,ite_eq_left rfl,Nat.cast_one]
  · intro j _ hj
    by_cases v : vacuum j = 0
    · rw [v,zero_mul]
    rw [show fusionMultiplicity ℂ b.rep j.rep b.rep = 0 from
      Classical.byContradiction fun h => (gap j hj v).not_ge (fixed_channel_bound b j h),mul_zero]

end CatLib.FusionCenter.Restriction
