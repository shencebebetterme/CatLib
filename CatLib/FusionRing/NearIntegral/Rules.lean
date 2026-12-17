/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:36:26 +08:00
-/
module

public import CatLib.FusionRing.BasedRingTrace
public import CatLib.FusionRing.Dimension.FusionFPDimension
public import CatLib.FusionRing.Dimension.RegularCharacter

/-! # Near-integral fusion rules

Dong and Schopieray, arXiv:2407.15955, §3.1. The complement of one
distinguished basis element is the basis of a fusion subring. No
commutativity of the fusion ring is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped Classical
open Finset

variable {I A : Type*} [Ring A] (B : BasedRingData I A)

/-- The labels other than ρ contain the unit and are closed under duality
and multiplication. Involutivity makes dual closure equivalent to ρ* = ρ. -/
structure IsNearIntegralAt (ρ : I) : Prop where
  nonunit : B.basis ρ ≠ 1
  selfDual : B.dual ρ = ρ
  closed : ∀ i j, i ≠ ρ → j ≠ ρ → B.coeff i j ρ = 0

/-- The only free coefficient in the extra fusion rule. -/
def nearKappa (ρ : I) : ℤ := B.coeff ρ ρ ρ

/-- The global FP dimension of the complementary subring. -/
def nearMass [Fintype I] (ρ : I) : ℝ :=
  ∑ i ∈ univ.erase ρ, B.fpDim (B.basis i) ^ 2

namespace IsNearIntegralAt
variable {B} {ρ : I} (h : B.IsNearIntegralAt ρ)
local notation "b" => B.basis
local notation "d" => (fun i => B.fpDim (B.basis i))
local notation "κ" => B.nearKappa ρ
local notation "N" => B.nearMass ρ
include h

theorem dual_ne {i : I} (hi : i ≠ ρ) : B.dual i ≠ ρ :=
  fun e => hi (B.dual.injective (e.trans h.selfDual.symm))

theorem mul_exceptional {i : I} (hi : i ≠ ρ) :
    b i * b ρ = B.coeff i ρ ρ • b ρ := by
  apply (b).repr.injective
  ext l
  rw [map_zsmul, Module.Basis.repr_self]
  by_cases e : l = ρ
  · subst l
    simp [PositiveBasis.coeff]
  · have z : B.coeff i ρ l = 0 := by
      rw [B.coeff_rotate, h.selfDual]
      exact h.closed _ _ (h.dual_ne e) hi
    simpa [PositiveBasis.coeff, Finsupp.single_eq_of_ne e] using z

theorem exceptional_mul {i : I} (hi : i ≠ ρ) :
    b ρ * b i = B.coeff ρ i ρ • b ρ := by
  apply (b).repr.injective
  ext l
  rw [map_zsmul, Module.Basis.repr_self]
  by_cases e : l = ρ
  · subst l
    simp [PositiveBasis.coeff]
  · have z : B.coeff ρ i l = 0 := by
      simpa only [B.dual_involutive l, h.selfDual, h.closed _ _ hi (h.dual_ne e)] using
        B.coeff_cyclic ρ i (B.dual l)
    simpa [PositiveBasis.coeff, Finsupp.single_eq_of_ne e] using z

variable [Fintype I] (hu : B.IsUnital)
include hu

theorem integral_left {i : I} (hi : i ≠ ρ) : (B.coeff i ρ ρ : ℝ) = d i := by
  let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  have e := congrArg f (h.mul_exceptional hi)
  rw [map_mul, map_zsmul, zsmul_eq_mul] at e
  exact mul_right_cancel₀ (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) ρ).ne' e.symm

theorem integral_right {i : I} (hi : i ≠ ρ) : (B.coeff ρ i ρ : ℝ) = d i := by
  let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  have e := congrArg f (h.exceptional_mul hi)
  rw [map_mul, map_zsmul, zsmul_eq_mul, mul_comm (f (b ρ))] at e
  exact mul_right_cancel₀ (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) ρ).ne' e.symm

theorem square_coeff {i : I} (hi : i ≠ ρ) : (B.coeff ρ ρ i : ℝ) = d i := by
  rw [B.coeff_rotate, h.selfDual, h.integral_left hu (h.dual_ne hi)]
  exact B.fpDim_dual i

theorem mass_pos : 0 < N := by
  obtain ⟨u, he⟩ := show ∃ u, B.basis u = 1 from hu
  have ne : u ≠ ρ := fun e => h.nonunit (e ▸ he)
  exact sum_pos' (fun _ _ => sq_nonneg _)
    ⟨u, mem_erase.mpr ⟨ne, mem_univ _⟩,
      pow_pos (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) u) 2⟩

/-- Equation (5) for the positive root. -/
theorem quadratic : d ρ ^ 2 = (κ : ℝ) * d ρ + N := by
  let f := B.fpDimRingHom hu (B.isTransitive_of_unital hu)
  change f (b ρ) ^ 2 = _
  rw [sq, ← map_mul, ← B.sum_coeff_smul ρ ρ, map_sum,
    ← sum_erase_add _ _ (mem_univ ρ), add_comm]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul]
  apply congrArg ((κ : ℝ) * d ρ + ·)
  apply sum_congr rfl
  intro i hi
  rw [h.square_coeff hu (mem_erase.mp hi).1, sq]
  rfl

theorem kappa_lt : (κ : ℝ) < d ρ := by
  apply lt_of_mul_lt_mul_right _ (B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) ρ).le
  rw [← sq, h.quadratic hu]
  exact lt_add_of_pos_right _ (h.mass_pos hu)

/-- Lemma 3.2. An integral exceptional dimension forces κ < N. -/
theorem kappa_lt_mass {n : ℤ} (hn : d ρ = (n : ℝ)) : (κ : ℝ) < N := by
  have small := h.kappa_lt hu
  rw [hn] at small
  have le : κ + 1 ≤ n := Int.add_one_le_of_lt (by exact_mod_cast small)
  have bound : (κ : ℝ) + 1 ≤ d ρ := by rw [hn]; exact_mod_cast le
  have pos := B.fpDim_basis_pos hu (B.isTransitive_of_unital hu) ρ
  nlinarith [h.quadratic hu, mul_le_mul_of_nonneg_right bound pos.le]

end IsNearIntegralAt
end CatLib.BasedRingData
