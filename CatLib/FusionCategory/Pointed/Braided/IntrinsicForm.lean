/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 19:14:55 +08:00
-/
module
public import CatLib.Algebra.QuadraticForm.MetricGroup

public import CatLib.FusionCategory.Pointed.Braided.PrescribedDegrees
public import CatLib.TensorCategory.PreMetricGroupOf
import CatLib.FusionCategory.Pointed.Braided.PreMetricGroup
import CatLib.FusionCategory.Pointed.Braided.NonDegeneracy

/-! # The intrinsic pre-metric group of a pointed category (R607–608)

Relate the multiplicative polarization and the linear polar form. Finiteness
and independence of characters give perfectness even in positive characteristic.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace PointedBraiding
attribute [local instance] Abelian.hasFiniteBiproducts
section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
  [FusionCategory k C] [BraidedCategory C]

/-- Self-braiding on the actual representatives, in intrinsic coordinates. -/
theorem self_fusionForm (x : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (β_ (rep x) (rep x)).hom = ((fusionForm k C).q x : k) • 𝟙 _ := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact self_spec (split_of_isAlgClosed C k) x

theorem centralizes_rep_iff (x y : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    Centralizes (rep x) (rep y) ↔ polarization (fusionForm k C).q x y = 1 := by
  let := finiteUnits k C
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : Simple (rep x ⊗ rep y) := ((invertible x).tensor (invertible y)).simple
  let s := split_of_isAlgClosed C k
  have p : polarization (fusionForm k C).q x y = monodromy s x y := by
    change polarization (self s) x y = _
    rw [polarization, self_mul, mul_div_cancel_left, monodromy_comm]
  rw [p]
  change (β_ (rep x) (rep y)).hom ≫ (β_ _ _).hom = 𝟙 _ ↔ _
  rw [monodromy_spec s]
  constructor
  · intro e
    apply Units.ext
    apply smul_left_injective k (id_nonzero (rep x ⊗ rep y))
    dsimp only
    rw [e, Units.val_one, one_smul]
  · intro h
    rw [h, Units.val_one, one_smul]

end Fusion

variable (k : Type*) [Field k] [IsAlgClosed k] (C : Type*) [Category* C]
  [PointedFusionCategory k C] [BraidedCategory C]

/-- The relation in R607 holds for the particular form constructed by CatLib. -/
theorem preMetricGroupOf :
    letI := finiteUnits k C
    CatLib.TensorCategory.IsPreMetricGroupOf k C (fusionForm k C).asPreMetricGroup := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  exact ⟨rep, units_groupOfSimples k C, fun _ _ i =>
    self_spec_of_iso (split_of_isAlgClosed C k) i.some⟩

theorem transparent_rep_iff (x : (Skeleton C)ˣ) :
    letI := finiteUnits k C
    (∀ Y, Centralizes (rep x) Y) ↔ ∀ y, polarization (fusionForm k C).q x y = 1 := by
  let := AdmitsFusion.ofExisting k C
  let := finiteUnits k C
  simp only [← mugerCenter_iff, polarization, div_eq_one]
  exact (units_groupOfSimples k C).mugerCenter_iff_radical (q := (fusionForm k C).q)
    (self_fusionForm k C) x

theorem metric_iff_muger :
    letI := finiteUnits k C
    (fusionForm k C).IsMetric ↔ IsMugerNondegenerate C := by
  let := AdmitsFusion.ofExisting k C
  let := finiteUnits k C
  rw [← hasTrivialMugerCenter_iff_isMugerNondegenerate]
  simp only [PreMetricForm.IsMetric, polarization, div_eq_one]
  exact ((units_groupOfSimples k C).hasTrivialMugerCenter_iff_radical
    (q := (fusionForm k C).q) (self_fusionForm k C)).symm

theorem muger_iff_perfect :
    letI := finiteUnits k C
    IsMugerNondegenerate C ↔ Function.Bijective (fusionForm k C).asQuadraticMap.polarBilin :=
  letI := finiteUnits k C
  (metric_iff_muger k C).symm.trans (PreMetricForm.isMetric_iff_bijective _)

end PointedBraiding
end CatLib
