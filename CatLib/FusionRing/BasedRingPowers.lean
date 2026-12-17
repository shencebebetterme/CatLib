/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionRing.ComplexBasedRing
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Occurrence of the unit in powers of a fusion ring basis vector -/

@[expose] public section
noncomputable section
open scoped TensorProduct Classical
namespace CatLib
variable {ι A : Type*} [Ring A] [Fintype ι]

/-- Multiplication preserves the cone spanned over the natural numbers by a positive basis. -/
theorem PositiveBasis.mul_coords_nonneg (B : PositiveBasis ι A) {x y : A}
    (hx : ∀ i, 0 ≤ B.basis.repr x i) (hy : ∀ j, 0 ≤ B.basis.repr y j) (k : ι) :
    0 ≤ B.basis.repr (x * y) k := by
  change 0 ≤ B.basis.coord k (x * y)
  rw [← B.basis.sum_repr x, ← B.basis.sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    _root_.mul_nonneg (hy i) (_root_.mul_nonneg (hx j) (B.mul_nonneg j i k))

namespace BasedRingData
variable (B : BasedRingData ι A)

omit [Fintype ι] in
/-- For a simple unit, the unit-support trace selects its coefficient. -/
theorem tau_eq_unit_coord {u : ι} (hu : B.basis u = 1) : B.tau = B.basis.coord u := by
  apply B.basis.ext
  intro j
  rw [B.tau_basis, ← hu, Module.Basis.repr_self, Module.Basis.coord_apply, Module.Basis.repr_self]
  by_cases h : u = j <;> simp [h, eq_comm]

omit [Fintype ι] in
/-- The coefficients of a basis vector are nonnegative. -/
theorem basis_coords_nonneg (i j : ι) : 0 ≤ B.basis.repr (B.basis i) j := by
  simp [Finsupp.single_apply]; split <;> decide

/-- Left multiplication by a basis vector cannot annihilate a nonzero positive element.
Multiplication on the left by its dual gives back the original element plus a positive element. -/
theorem basis_mul_ne_zero_of_nonneg (hu : B.IsUnital) (i : ι) {x : A}
    (hx : ∀ j, 0 ≤ B.basis.repr x j) (hn : x ≠ 0) : B.basis i * x ≠ 0 := by
  obtain ⟨u, hu⟩ := hu
  let a := B.basis (B.dual i) * B.basis i
  have ua : B.basis.repr a u = 1 := by
    have h := B.tau_mul (B.dual i) i
    simpa [a, B.tau_eq_unit_coord hu, Module.Basis.coord_apply] using h
  have diff (j : ι) : 0 ≤ B.basis.repr (a - 1) j := by
    simp only [map_sub, Finsupp.sub_apply]
    by_cases h : u = j
    · subst j
      rw [ua, ← hu, Module.Basis.repr_self]
      simp
    · rw [← hu, Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm h), sub_zero]
      exact B.mul_nonneg _ _ _
  intro h
  have eq : (a - 1) * x = -x := by simp [a, sub_mul, mul_assoc, h]
  apply hn
  apply B.basis.repr.injective
  ext j
  have p := B.mul_coords_nonneg diff hx j
  rw [eq, map_neg, Finsupp.neg_apply] at p
  simpa using le_antisymm (neg_nonneg.mp p) (hx j)

/-- No power of a basis vector of a fusion ring vanishes. -/
theorem basis_pow_ne_zero (hu : B.IsUnital) (i : ι) (n : ℕ) : B.basis i ^ n ≠ 0 := by
  have pos (m : ℕ) : ∀ j, 0 ≤ B.basis.repr (B.basis i ^ m) j := by
    induction m with
    | zero => simpa using B.one_nonneg
    | succ m ih => simpa [pow_succ'] using B.mul_coords_nonneg (B.basis_coords_nonneg i) ih
  induction n with
  | zero =>
    obtain ⟨u, hu⟩ := hu
    simpa only [pow_zero, ← hu] using B.basis.ne_zero u
  | succ m ih => simpa [pow_succ'] using B.basis_mul_ne_zero_of_nonneg hu i (pos m) ih

/-- Every fusion ring is transitive: duality identifies the sought coefficient
with a coefficient in a nonzero product of two basis vectors. -/
theorem isTransitive_of_unital (hu : B.IsUnital) : B.IsTransitive := by
  have nz (i j : ι) : ∃ k, B.coeff i j k ≠ 0 := by
    by_contra! h
    apply B.basis_mul_ne_zero_of_nonneg hu i (B.basis_coords_nonneg j) (B.basis.ne_zero j)
    rw [← B.sum_coeff_smul]; simp [h]
  intro i j
  constructor
  · obtain ⟨k, hk⟩ := nz (B.dual j) i
    refine ⟨B.dual k, ?_⟩
    rwa [B.coeff_rotate, B.dual_involutive]
  · obtain ⟨k, hk⟩ := nz i (B.dual j)
    refine ⟨B.dual k, ?_⟩
    have eq := B.coeff_cyclic (B.dual k) i (B.dual j)
    rw [B.dual_involutive j, B.dual_involutive k] at eq
    rwa [eq]

/-- The unit has a positive coefficient in some strictly positive power of each basis
vector. This is the based-ring form of EGNO 4.11.3. -/
theorem exists_pos_power_unit_coeff {u : ι} (hu : B.basis u = 1) (i : ι) :
    ∃ n : ℕ, B.basis.repr (B.basis i ^ (n + 1)) u ≠ 0 := by
  by_contra! h
  let := B.integralStar
  let := complexStarModule (A := A)
  let := B.basis.baseChange ℂ |>.finiteDimensional_of_finite
  let inc : A →ₐ[ℤ] ℂ ⊗[ℤ] A := Algebra.TensorProduct.includeRight
  have ht (n : ℕ) : B.complexTrace ((inc (B.basis i)) ^ (n+1)) = 0 := by
    rw [← map_pow]
    change B.complexTrace ((1 : ℂ) ⊗ₜ[ℤ] (B.basis i ^ (n+1))) = 0
    rw [B.complexTrace_tmul, B.tau_eq_unit_coord hu, Module.Basis.coord_apply, h]
    simp
  obtain ⟨n, hn⟩ := B.complexTrace_positive.isNilpotent_of_trace_powers ht
  apply B.basis_pow_ne_zero ⟨u, hu⟩ i n
  rw [← map_pow] at hn
  apply B.basis.repr.injective
  ext j
  have hh := congrArg (fun x => (B.basis.baseChange ℂ).repr x j) hn
  change (B.basis.baseChange ℂ).repr ((1 : ℂ) ⊗ₜ[ℤ] (B.basis i ^ n)) j = _ at hh
  simpa using hh

end BasedRingData
end CatLib
