/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Transferred divisibility of levels from CatLib.Modular.CongruenceGeneratorTest.
-/
module
/-
The level of a normal congruence subgroup of the modular group.
-/
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.LinearCombination

@[expose] public section
/-! # The level of a normal congruence subgroup of `SL(2, ℤ)` -/

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

namespace ModularGroup

/-- The conjugate `S * T ^ (-k) * S⁻¹` is the lower unitriangular matrix `!![1, 0; k, 1]`. -/
theorem coe_S_mul_T_zpow_mul_S_inv (k : ℤ) :
    ((S * T ^ (-k) * S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; k, 1] := by
  rw [S_inv]
  simp only [coe_mul, coe_neg, coe_S, coe_T_zpow, Matrix.mul_fin_two, Matrix.neg_of]
  simp

/-- The `m`-th power of `T` lies in the principal congruence subgroup of level `m`. -/
theorem T_pow_mem_Gamma (m : ℕ) : T ^ m ∈ Gamma m := by
  have h := ModularGroup_T_pow_mem_Gamma (m : ℤ) (m : ℤ) dvd_rfl
  rwa [zpow_natCast, Int.natAbs_natCast] at h

/-- Subgroup membership on the two standard generators suffices. -/
theorem mem_of_generators (H : Subgroup SL(2, ℤ)) (s : S ∈ H) (t : T ∈ H)
    (g : SL(2, ℤ)) : g ∈ H := by
  have h : Subgroup.closure {S, T} ≤ H := by
    rw [Subgroup.closure_le]
    exact Set.insert_subset s (Set.singleton_subset_iff.mpr t)
  rw [SpecialLinearGroup.SL2Z_generators] at h
  exact h (Subgroup.mem_top g)

end ModularGroup

namespace CatLib.CongruenceProjection

/-- Increasing the level by a multiple decreases the principal subgroup. -/
theorem gamma_le_of_dvd {n m : ℕ} (h : n ∣ m) :
    CongruenceSubgroup.Gamma m ≤ CongruenceSubgroup.Gamma n := by
  let f := ZMod.castHom h (ZMod n)
  intro g hg
  obtain ⟨a,b,c,d⟩ := CongruenceSubgroup.Gamma_mem.mp hg
  apply CongruenceSubgroup.Gamma_mem.mpr
  exact ⟨by simpa only [map_intCast,map_one] using congrArg f a,
    by simpa only [map_intCast,map_zero] using congrArg f b,
    by simpa only [map_intCast,map_zero] using congrArg f c,
    by simpa only [map_intCast,map_one] using congrArg f d⟩

end CatLib.CongruenceProjection

namespace ModularGroup

section Hom

variable {G : Type*} [Group G] (f : SL(2, ℤ) →* G)

/-- If the kernel of a homomorphism `f` out of `SL(2, ℤ)` contains the principal congruence
subgroup of level `m`, then the order of `f T` divides `m`. -/
theorem orderOf_map_T_dvd_of_Gamma_le_ker {m : ℕ} (h : Gamma m ≤ f.ker) : orderOf (f T) ∣ m := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← map_pow]
  exact h (T_pow_mem_Gamma m)

/-- A homomorphism out of `SL(2, ℤ)` whose kernel contains a principal congruence subgroup of
nonzero level has finite image. -/
theorem finite_range_of_Gamma_le_ker {M : ℕ} (hM : M ≠ 0) (hf : Gamma M ≤ f.ker) :
    Finite f.range := by
  have : NeZero M := ⟨hM⟩
  have h1 : f.ker.FiniteIndex := Subgroup.finiteIndex_of_le hf
  have h2 : Finite (SL(2, ℤ) ⧸ f.ker) := Subgroup.finite_quotient_of_finiteIndex
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange f).toEquiv

end Hom

end ModularGroup
