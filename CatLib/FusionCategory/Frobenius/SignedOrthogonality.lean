/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:44:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DimensionField
public import CatLib.FusionCategory.Frobenius.OrbitFactors
public import CatLib.NumberTheory.ComplexEmbeddings
public import Mathlib.RingTheory.Trace.Basic

/-! # A rational projector on signed dimensions of an adjoint orbit

Use the categorical product formula to put each entry in the stage
field. Reciprocity makes conjugate eigenvectors orthogonal even on
an orbit outside the stage. No pivot on the base category is needed.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open CategoryTheory MonoidalCategory FusionCenter Finset Module
open IntrinsicSphericalization BalancedCover IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (B)
local notation "M" => signedCoefficient C
local notation "O" n:arg x:arg => univ.filter (· ∈ piece C n x)
local notation "K" n:arg => dimField (T n)
local notation "A" => ℂ ≃ₐ[ℚ] ℂ
variable {n : ℕ} {x y a : SimpleClass C} {s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep}


theorem finite_stage (C : Type*) [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] (n : ℕ) :
    FiniteDimensional ℚ (dimField ((fusionBasedRingData (C := C) ℂ).upperCentralSeries n)) := by
  change FiniteDimensional ℚ (dimField ((fusionBasedRingData (C := C) ℂ).upperCentralSeries n)).toSubalgebra.toSubmodule
  rw [field_space (closed_stage _ n)]
  exact finiteSpace _

theorem mass_ne (n : ℕ) (x : I) : weight C n x ≠ 0 := by
  intro z
  apply categoricalDimOfIso_ne_zero ℂ (simpleDoubleDualIso (C := C) ℂ)
  rw [index_weight _ x n,z,mul_zero]

theorem product_mem (hy : y ∈ piece C n x) : d x * d y ∈ K n := by
  rw [orbit_product hy]
  refine (K n).mul_mem ((K n).natCast_mem _) ((K n).sum_mem fun i hi => ?_)
  exact (K n).mul_mem ((K n).intCast_mem _)
    ((field_mem (closed_stage (B) n)).mpr (member (mem_filter.mp hi).2))

theorem mass_mem (n : ℕ) (x : I) : weight C n x ∈ K n := by
  rw [weight_relative]
  refine (K n).mul_mem ((K n).natCast_mem _) ((K n).sum_mem fun i hi => ?_)
  exact (K n).pow_mem ((field_mem (closed_stage (B) n)).mpr (member (mem_filter.mp hi).2)) 2

theorem row_on_orbit (ha : a ∈ T n) (hy : y ∈ piece C n x) :
    ∑ j ∈ O n x, (M a y j : ℂ) * d j = d a * d y := by
  rw [← (signed_weights C).row]
  apply sum_subset (subset_univ _)
  intro j _ miss
  suffices z : (M a y j : ℂ) = 0 by rw [z,zero_mul]
  by_contra nz
  exact miss (mem_filter.mpr ⟨mem_univ _,trans (B) (closed_stage (B) n) hy
    ⟨a,ha,(signed_weights C).support _ _ _ nz⟩⟩)

theorem orthogonal (σ : A) (ha : a ∈ T n) (move : σ (d a) ≠ d a) (x : I) :
    ∑ j ∈ O n x, σ (d j) * d j = 0 := by
  have dual : (B).dual a ∈ T n := (closed_stage (B) n).dual ha
  have col (i : I) (hi : i ∈ O n x) : ∑ j ∈ O n x, (M a j i : ℂ) * d j = d a * d i := by
    have flip (j : I) : M a j i = M (fusionDualClass ℂ a) i j := by
      unfold signedCoefficient
      rw [sign_reciprocity C a j i false,sign_reciprocity C a j i true]
    simp_rw [flip]
    exact (row_on_orbit dual (mem_filter.mp hi).2).trans
      (congrArg (· * d i) (simpleDimension_dual C a))
  apply (mul_eq_zero.mp (show (σ (d a) - d a) * (∑ j ∈ O n x, σ (d j) * d j) = 0 from ?_)).resolve_left
    (sub_ne_zero.mpr move)
  rw [sub_mul,sub_eq_zero,mul_sum,mul_sum]
  calc
    _ = ∑ j ∈ O n x, ∑ i ∈ O n x, (M a j i : ℂ) * σ (d i) * d j := by
      apply sum_congr rfl
      intro j hj
      rw [← mul_assoc,← map_mul,← row_on_orbit ha (mem_filter.mp hj).2,map_sum,sum_mul]
      simp only [map_mul,map_intCast]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i hi
      rw [mul_left_comm,← col i hi,mul_sum]
      exact sum_congr rfl fun j _ => by ring

end CatLib.Frobenius.Tower.OrbitDegree
