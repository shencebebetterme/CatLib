/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The level of a normal congruence subgroup of the modular group.
-/
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.ZMod.Units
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

/-- The principal congruence subgroups decrease along divisibility. -/
theorem Gamma_le_Gamma_of_dvd {d m : ℕ} (h : d ∣ m) : Gamma m ≤ Gamma d := by
  intro g hg
  have key : ∀ x y : ℤ, (x : ZMod m) = y → (x : ZMod d) = y := by
    intro x y hxy
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy ⊢
    exact dvd_trans (Int.natCast_dvd_natCast.mpr h) hxy
  obtain ⟨h00, h01, h10, h11⟩ := Gamma_mem.mp hg
  refine Gamma_mem.mpr ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast key _ 1 (by exact_mod_cast h00)
  · exact_mod_cast key _ 0 (by exact_mod_cast h01)
  · exact_mod_cast key _ 0 (by exact_mod_cast h10)
  · exact_mod_cast key _ 1 (by exact_mod_cast h11)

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
