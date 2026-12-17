/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:16:32 +08:00
-/
module

public import CatLib.FusionRing.CharacterOrthogonality
public import CatLib.FusionRing.Dimension.FPDimFunctoriality
public import CatLib.FusionRing.Dimension.PositiveModulePerron
public import CatLib.FusionRing.Dimension.SmallDimensions
public import CatLib.FusionRing.FibonacciAction.Braid
public import CatLib.FusionRing.Grading.AdjointComponents
public import CatLib.FusionRing.Grading.WeakIntegralGrading
public import CatLib.FusionRing.Table.CasimirSpectrum
public import CatLib.FusionRing.Table.MultiplicityBounds

/-! # Based rings, fusion tables and Frobenius–Perron dimension -/

/-! A symmetric nonnegative integral matrix with `A² = I + A` is a matching
with a loop on one end of each edge. Two such matrices have small components
under a braid relation of length two or three. -/
#check CatLib.IsFibonacciAction.partner
#check CatLib.IsFibonacciAction.one_loop
#check CatLib.IsFibonacciAction.weights_of_commute
#check CatLib.IsFibonacciAction.weights_of_braid

/-! ## The distinguished basis -/

-- A positive integral basis has `0 ≤ B.coeff i j k` and nonnegative unit coordinates.
-- A based ring adds duality and the pairing `B.tau (B.basis i * B.basis j)`.
#check CatLib.PositiveBasis
#check CatLib.BasedRingData

-- A fusion ring has finite rank and `∃ u, B.basis u = 1`. Each basis element
-- has a positive power in whose expansion the unit occurs.
#check CatLib.BasedRingData.IsFusion
#check CatLib.BasedRingData.exists_pos_power_unit_coeff

-- Distinct characters pair to zero on the basis and its dual, even for multifusion rings.
-- The pairing is `∑ i, χ (B.basis i) * ψ (B.basis (B.dual i))`.
#check CatLib.BasedRingData.character_orthogonality

/-! ## The positive character and its eigenvectors -/

-- Extend the spectral radii of left multiplication by `ℤ`-linearity.
-- For a unital transitive basis this gives a ring map `A →+* ℝ`, uniquely
-- characterized among complex characters by nonnegativity on the basis.
#check CatLib.PositiveBasis.fpDim
#check CatLib.PositiveBasis.fpDimRingHom
#check CatLib.PositiveBasis.eq_fpDim_of_nonnegative

-- The spectral formula holds on the entire positive cone. A ring map `f`
-- preserving this cone satisfies `C.fpDim (f a) = B.fpDim a`.
#check CatLib.PositiveBasis.fpDim_eq_spectralRadius_of_nonneg
#check CatLib.PositiveBasis.fpDim_map

-- Each basis dimension `r` is an algebraic integer with `1 ≤ r` and
-- `‖z‖ ≤ r` for every conjugate `z`. In a fusion ring, `r < 2` forces
-- `r = 2 * Real.cos (Real.pi / n)` for some `3 ≤ n`.
#check CatLib.PositiveBasis.fpDim_basis_integral_conjugates
#check CatLib.BasedRingData.fpDim_eq_two_cos_of_lt_two

-- The dimensions give a regular eigenvector. For an irreducible positive
-- module the positive common eigenvector is unique up to scaling by `c > 0`.
#check CatLib.BasedRingData.fpDim_isRegularElement
#check CatLib.PositiveModuleBasis.exists_unique_positive_regular

/-! ## Gradings and integrality -/

-- Every grading `d` factors uniquely via `d.lift B` through the group with
-- relations `degree k = degree i * degree j` whenever `B.coeff i j k ≠ 0`.
#check CatLib.PositiveBasis.universalGrading
#check CatLib.PositiveBasis.Grading.lift_unique

-- Equal universal degrees characterize the adjoint components. For a faithful
-- grading by a finite group, `B.globalFPDim = Fintype.card G * B.componentFPDim γ 1`.
#check CatLib.BasedRingData.universalDegree_eq_iff_sameComponent
#check CatLib.BasedRingData.globalFPDim_eq_card_mul_neutral

-- Weak integrality gives a grading by square classes, with dimensions
-- `m * Real.sqrt d` for a fixed squarefree `d` in each component.
-- If the global dimension is an odd integer, all dimensions are integral.
#check CatLib.BasedRingData.exists_dimension_grading
#check CatLib.BasedRingData.isIntegral_of_odd_globalFPDim

/-! ## From finite tables to rings -/

-- A table stores `t i j k : ℕ`. Its unit, duality and associativity laws
-- give a based ring of integral matrices with exactly these coefficients.
#check CatLib.FusionTable
#check CatLib.FusionTable.Laws
#check CatLib.FusionTable.Laws.basedRingData
#check CatLib.FusionTable.Laws.basedRingData_coeff

-- Relabeling the table is equivalent to a basis-preserving ring isomorphism.
#check CatLib.FusionTable.isomorphic_iff_based_ring_equiv

-- The spectral row `t.fpDim` is the unique positive solution of
-- `d i * d j = ∑ k, (t i j k : ℝ) * d k` for a table satisfying the laws.
#check CatLib.FusionTable.Laws.fpDim_dimensionCharacter
#check CatLib.FusionTable.DimensionCharacter.unique

-- Every coefficient is bounded by each of the three dimensions, so
-- `(t.multiplicity : ℝ) ^ 2 ≤ t.globalFPDim`.
#check CatLib.FusionTable.Laws.coefficient_le_min_fpDim
#check CatLib.FusionTable.Laws.multiplicity_sq_le_globalFPDim

-- Given `n` distinct complex characters in rank `n`, their formal codegrees
-- give the linear factors of `t.codegreeMatrix.charpoly` over `ℂ`.
#check CatLib.FusionTable.Laws.codegreeMatrix_charpoly
