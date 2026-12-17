/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:04:02 +08:00
-/
module

public import CatLib.FusionRing.CharacterCompleteness
public import CatLib.NumberTheory.TotalPositivity
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The determinant of multiplication from a complete character table -/

@[expose] public section
noncomputable section
namespace CatLib
open Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {A I : Type*} [Ring A] [Fintype I]

/-- A complete family of distinct complex characters diagonalizes left
multiplication on a finite free integral ring. -/
theorem det_lmul_eq_prod_characters (B : Module.Basis I ℤ A) (χ : I → A →+* ℂ)
    (inj : Function.Injective χ) (x : A) :
    ((LinearMap.det (Algebra.lmul ℤ A x) : ℤ) : ℂ) = ∏ i, χ i x := by
  let H : Matrix I I ℂ := fun i j => χ i (B j)
  let M := LinearMap.toMatrix B B (Algebra.lmul ℤ A x)
  let η := Int.castRingHom ℂ
  have hH : IsUnit H := Matrix.linearIndependent_row_iff_isUnit.mp (characterRows_linearIndependent B χ inj)
  have intertwine : H * M.map η = diagonal (fun i => χ i x) * H := by
    ext i j
    rw [Matrix.mul_apply,Matrix.diagonal_mul]
    simp only [M,Matrix.map_apply,LinearMap.toMatrix_apply,Algebra.coe_lmul_eq_mul,LinearMap.mul_apply',η,Int.coe_castRingHom]
    change ∑ k, χ i (B k) * ((B.repr (x * B j) k : ℤ) : ℂ) = χ i x * χ i (B j)
    conv_rhs => rw [←map_mul,←B.sum_repr (x * B j),map_sum]
    simp [zsmul_eq_mul,mul_comm]
  have det := congrArg Matrix.det intertwine
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,mul_comm (∏ i, χ i x)] at det
  have h := mul_left_cancel₀ (H.isUnit_iff_isUnit_det.mp hH).ne_zero det
  change (η.mapMatrix M).det = _ at h
  rw [←RingHom.map_det] at h
  simpa only [M,η,LinearMap.det_toMatrix,Int.coe_castRingHom] using h

/-- A character quotient with numerator and denominator permuted by
Galois conjugation gives an actual unit of the integral ring. -/
theorem isUnit_of_character_quotients (B : Module.Basis I ℤ A) (χ : I → A →+* ℂ)
    (inj : Function.Injective χ) (x : A) (f : (A →+* ℂ) → ℂ) (σ : ℂ ≃+* ℂ)
    (nz : ∀ i, f (χ i) ≠ 0)
    (values : ∀ i, χ i x = f (χ i) / f (σ.toRingHom.comp (χ i))) :
    IsUnit x := by
  let e := Equiv.ofBijective χ ⟨inj,characters_exhaustive B χ inj rfl⟩
  let G : (A →+* ℂ) ≃ (A →+* ℂ) :=
    ⟨fun ψ => σ.toRingHom.comp ψ,fun ψ => σ.symm.toRingHom.comp ψ,
      fun ψ => by ext a; simp,fun ψ => by ext a; simp⟩
  let π := (e.trans G).trans e.symm
  have perm (i) : χ (π i) = σ.toRingHom.comp (χ i) := e.apply_symm_apply _
  have prod := π.prod_comp (fun i => f (χ i))
  have val : ((LinearMap.det (Algebra.lmul ℤ A x) : ℤ) : ℂ) = 1 := by
    rw [det_lmul_eq_prod_characters B χ inj]
    simp only [values,←perm,Finset.prod_div_distrib,prod,div_self (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)]
  let := Module.Free.of_basis B
  let := Module.Finite.of_basis B
  apply (Algebra.lmul_isUnit_iff (R := ℤ)).mp
  apply (LinearMap.isUnit_iff_isUnit_det _).mpr
  rw [show LinearMap.det (Algebra.lmul ℤ A x) = 1 by exact_mod_cast val]
  exact isUnit_one

/-- If every complex character is positive at an element of an integral
finite free ring, each of its character values is a totally positive
algebraic integer. -/
theorem character_totallyPositive_of_positive_values (B : Module.Basis I ℤ A) (x : A)
    (positive : ∀ ψ : A →+* ℂ, ∃ t : ℝ, 0 < t ∧ ψ x = (t : ℂ)) (χ : A →+* ℂ) :
    IsTotallyPositiveAlgebraic (χ x) ∧ IsIntegral ℤ (χ x) := by
  let := Module.Finite.of_basis B
  have int (y : A) : IsIntegral ℤ (χ y) := (IsIntegral.of_finite ℤ y).map χ.toIntAlgHom
  let ξ := χ.codRestrict (algebraicClosure ℚ ℂ) fun y =>
    mem_algebraicClosure_iff'.mpr ((int y).tower_top (A := ℚ))
  exact ⟨⟨(ξ x).property,fun σ => positive (σ.toRingHom.comp ξ)⟩,int x⟩

end CatLib
