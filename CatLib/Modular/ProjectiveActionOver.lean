/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:56:16 +08:00
-/
module

public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.Modular.GroupPresentation
import CatLib.QuantumTopology.ModularMatrices
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective

/-! # The projective modular action over an algebraically closed field

We use EGNO 8.16.1 with the unnormalized Hopf-link matrix and inverse twists.
The projective action needs no choice of a square root of the global dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory Matrix
open scoped Classical MatrixGroups
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
  (hm : r.IsModular k)

local notation "L" => SimpleClass C
local notation "S" => r.sMatrix k
local notation "t" => twistScalar k r
local notation "T" => diagonal (fun i : L => (t i)⁻¹)
local notation "D" => ∑ i : L, ribbonSimpleDimensionOver k r i ^ 2
local notation "g₋" => negativeGaussSum k r

include hm

/-- The fourth power of the categorical S-matrix is a scalar matrix. -/
theorem sMatrix_pow_four_over :
    S ^ 4 = D ^ 2 • (1 : Matrix L L k) := by
  let := BraidedFusionCategory.ofExisting k C
  exact (QuantumTopology.modularRelations k r hm).2

/-- The cubic relation uses the negative Gauss sum with inverse twists. -/
theorem sMatrix_mul_inverseTwist_cube_over : (S * T) ^ 3 = g₋ • S ^ 2 := by
  let := BraidedFusionCategory.ofExisting k C
  exact (QuantumTopology.modularRelations k r hm).1

/-- The other convention has the dual in the first index and uses the
positive Gauss sum with positive twists. -/
theorem dualSMatrix_mul_twist_cube_over :
    let U := Matrix.of fun i j : L => S (fusionDualClass k i) j
    (U * diagonal t) ^ 3 = positiveGaussSum k r • U ^ 2 := by
  let := BraidedFusionCategory.ofExisting k C
  exact QuantumTopology.dualModularRelation k r hm

omit hm in
/-- The inverse ribbon twist as an invertible diagonal matrix. -/
def ribbonTranslationGLOver : GL L k :=
  ⟨T, diagonal t, by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (Vafa.twistUnit k r i).ne_zero, by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (Vafa.twistUnit k r i).ne_zero⟩

/-- EGNO 8.16.1. Projective modular representation with its specified
generators. Any scalar normalization of `S` has the same image in PGL. -/
theorem exists_ribbonProjectiveRepresentation_over :
    ∃ ρ : SL(2, ℤ) →* PGL(L, k),
      ρ ModularGroup.S = ProjGenLinGroup.mk (isUnit_sMatrix_over k r hm).unit ∧
      ρ ModularGroup.T = ProjGenLinGroup.mk (ribbonTranslationGLOver k r) := by
  let s := (isUnit_sMatrix_over k r hm).unit
  let b := ribbonTranslationGLOver k r
  have nz := ribbonGlobalDimension_ne_zero_over k r hm
  have hn : g₋ ≠ 0 :=
    right_ne_zero_of_mul (show positiveGaussSum k r * g₋ ≠ 0 by
      rw [positive_mul_negativeGaussSum k r hm]
      exact nz)
  apply ModularGroupPresentation.exists_hom
  · have four : s ^ 4 = GeneralLinearGroup.scalar L (Units.mk0 (D ^ 2) (pow_ne_zero _ nz)) := by
      apply Units.ext
      change S ^ 4 = diagonal (fun _ : L => D ^ 2)
      rw [sMatrix_pow_four_over k r hm]
      ext i j
      simp [Matrix.smul_apply, Matrix.one_apply, diagonal_apply, mul_ite]
    rw [← map_pow, four, ProjGenLinGroup.mk_scalar]
  · have cube : (s * b) ^ 3 = GeneralLinearGroup.scalar L (Units.mk0 g₋ hn) * s ^ 2 := by
      apply Units.ext
      change (S * T) ^ 3 = diagonal (fun _ : L => g₋) * S ^ 2
      rw [sMatrix_mul_inverseTwist_cube_over k r hm]
      ext i j
      rw [Matrix.smul_apply, diagonal_mul, smul_eq_mul]
    rw [← map_mul, ← map_pow, cube, map_mul, ProjGenLinGroup.mk_scalar, one_mul, map_pow]

end CatLib.FusionCenter
