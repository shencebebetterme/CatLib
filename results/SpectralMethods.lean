/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:25:53 +08:00
-/
module

public import CatLib.LinearAlgebra.PerronFrobenius
public import CatLib.LinearAlgebra.PositiveTraceDecomposition
public import CatLib.LinearAlgebra.MomentNumerator
public import CatLib.LinearAlgebra.PrescribedGramRows
public import CatLib.NumberTheory.MaclaurinBounds

/-! # Eigenvalues, traces and reconstruction from finite data

For applications to fusion matrices see `results.GrothendieckRingsAndDimensions`.
For Gram matrices of restriction from the center see `results.CenterInduction`.
-/

/-! ## Perron–Frobenius theory -/

-- A nonnegative real matrix has a nonnegative eigenvector with `∑ i, v i = 1`
-- at the spectral radius. A strictly positive eigenvector determines that radius.
#check CatLib.exists_nonnegative_dominant_eigenvector
#check CatLib.spectralRadius_eq_of_positive_vector

-- For a strictly positive matrix, the Perron root is algebraically simple
-- and every other complex eigenvalue has strictly smaller absolute value.
#check CatLib.PositiveMatrix.perron_rootMultiplicity
#check CatLib.PositiveMatrix.norm_lt_perron
#check CatLib.perronFrobenius

/-! ## Positive traces on complex star algebras -/

-- In finite dimension a positive trace gives semisimplicity and a star
-- algebra decomposition into matrix blocks. In those coordinates
-- `t a = ∑ i, (w i : ℂ) * (e a i).trace` with `0 < w i`.
#check CatLib.IsPositiveTrace
#check CatLib.IsPositiveTrace.isSemisimpleRing
#check CatLib.IsPositiveTrace.exists_starAlgEquiv_matrix_blocks

/-! ## Moments and polynomial bounds -/

-- The moments `s m = ∑ i, w i * x i ^ m` satisfy the recurrence
-- `∑ k ∈ P.support, P.coeff k * s (m + k) = 0` if `P` vanishes on the nodes.
#check CatLib.powerMoment
#check CatLib.powerMoment_recurrence

-- For distinct nodes, recover the weights by interpolation or by dividing
-- the moment numerator at each node by the derivative of `∏ i, (X - C (x i))`.
#check CatLib.powerMoment_recover
#check CatLib.momentNumerator
#check CatLib.powerMoment_weight_eq_div_derivative

-- The matrix `H i j = s (i + j)` has determinant `det (vandermonde x) ^ 2 * ∏ i, w i`.
-- Over the reals, nonnegative weights give a positive semidefinite matrix.
#check CatLib.det_powerMoment_matrix
#check CatLib.posSemidef_powerMoment_matrix

-- Maclaurin's inequality bounds the elementary symmetric sums of nonnegative
-- numbers by `choose n k * mean ^ k` and thus bounds polynomial coefficients.
#check CatLib.esymm_le_choose_mul_mean_pow
#check CatLib.abs_coeff_le_choose_mul_mean_pow

/-! ## Gram factors over the natural numbers -/

-- A factorization `G = M.transpose * M` over `ℕ` needs at most `G.trace` nonzero
-- rows. This gives a finite test, also available with prescribed rows of `M`.
#check CatLib.exists_bounded_natGramFactor
#check CatLib.natGramFactorTest
#check CatLib.natGramFactorTest_iff
#check CatLib.natGramFactorTestWithRows_iff
