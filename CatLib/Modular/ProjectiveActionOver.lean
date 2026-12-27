/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:56:16 +08:00
-/
module

public import CatLib.Modular.IntegerGaussSumOver
public import CatLib.Modular.GroupPresentation
public import CatLib.Modular.Representation.Calculations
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

omit [IsAlgClosed k] [Fintype (SimpleClass C)] in
/-- The dual convention evaluates the same Hopf-link matrix in the row
of the dual simple. The ordinary and inverse twist matrices already have
the required diagonals by definition. -/
theorem dualSMatrix_eq_over :
    TensorCategory.dualSMatrix k r.θ = Matrix.of fun i j : L => S (fusionDualClass k i) j := by
  let := AdmitsFusion.ofExisting k C
  ext i j
  rw [TensorCategory.dualSMatrix_apply_eq_sMatrix, SimpleClass.dual_eq_fusionDualClass]
  rfl

include hm

/-- The fourth power of the categorical S-matrix is a scalar matrix. -/
theorem sMatrix_pow_four_over :
    S ^ 4 = D ^ 2 • (1 : Matrix L L k) := by
  rw [← premodularDim_eq_sum_over]
  exact hm.sMatrix_pow_four k

/-- The cubic relation uses the negative Gauss sum with inverse twists. -/
theorem sMatrix_mul_inverseTwist_cube_over : (S * T) ^ 3 = g₋ • S ^ 2 := by
  rw [← gaussSum_eq_negative]
  exact hm.sMatrix_mul_tMatrix_pow_three k

/-- The other convention has the dual in the first index and uses the
positive Gauss sum with positive twists. -/
theorem dualSMatrix_mul_twist_cube_over :
    let U := Matrix.of fun i j : L => S (fusionDualClass k i) j
    (U * diagonal t) ^ 3 = positiveGaussSum k r • U ^ 2 := by
  rw [← dualSMatrix_eq_over, ← gaussSum_eq_positive]
  exact hm.dualSMatrix_mul_twistMatrix_pow_three k

omit hm in
/-- The inverse ribbon twist as an invertible diagonal matrix. -/
def ribbonTranslationGLOver : GL L k :=
  let nz : ∀ i : L, t i ≠ 0 := fun i => (Vafa.twistUnit k r i).ne_zero
  ⟨T, diagonal t, ModularData.diagonal_inv_mul_diagonal nz,
    ModularData.diagonal_mul_diagonal_inv nz⟩

/-- EGNO 8.16.1. Projective modular representation with its specified
generators. Any scalar normalization of `S` has the same image in PGL. -/
theorem exists_ribbonProjectiveRepresentation_over :
    ∃ ρ : SL(2, ℤ) →* PGL(L, k),
      ρ ModularGroup.S = ProjGenLinGroup.mk (isUnit_sMatrix_over k r hm).unit ∧
      ρ ModularGroup.T = ProjGenLinGroup.mk (ribbonTranslationGLOver k r) := by
  have nz := ribbonGlobalDimension_ne_zero_over k r hm
  have hn : g₋ ≠ 0 :=
    right_ne_zero_of_mul (show positiveGaussSum k r * g₋ ≠ 0 by
      rw [positive_mul_negativeGaussSum k r hm]
      exact nz)
  obtain ⟨A, B, hA, hB, ρ, ⟨hS, hT⟩, _⟩ :=
    ModularGroupPresentation.exists_projLift_of_matrix S T _ _ hn (pow_ne_zero 2 nz)
      (ribbonTranslationGLOver k r).isUnit (sMatrix_mul_inverseTwist_cube_over k r hm)
      (sMatrix_pow_four_over k r hm)
  have hA' : A = (isUnit_sMatrix_over k r hm).unit := Units.ext hA
  have hB' : B = ribbonTranslationGLOver k r := Units.ext hB
  exact ⟨ρ, hA' ▸ hS, hB' ▸ hT⟩

end CatLib.FusionCenter
