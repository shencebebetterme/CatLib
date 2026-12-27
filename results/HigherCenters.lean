/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 19:59:50 +08:00
-/
module

public import CatLib.TwoCategory.HigherCenters

/-! # Braided 2-categories, centers and framed pairings -/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## Braiding and the loop obstruction -/

-- A braiding lifts objects to the center and makes the loop braiding symmetric.
#check Gray.Braiding.centralFullyFaithful
#check Gray.Braiding.loop_symmetry_of_braiding

-- The loop S-matrix has rank one. Nondegenerate loops constrain the existence of a braiding.
#check Gray.BraidedFusion.omega_sMatrix_rank
#check Gray.BraidedFusion.omega_modular_iff_vec
#check Gray.IsFusion.no_braiding_of_nondegenerate_loops

/-! ## Morita transport -/

-- Scalar centers admit a description by endofunctors and transport across bitorsors.
#check HigherCenter.centerToEnd
#check HigherCenter.Bitorsor.braidedCenters

-- Ordered Morita equivalences lift to braided center equivalences.
#check Gray.Ordered.Alg.braidedCenterEquivalence

/-! ## Pointed pairings -/

-- The framed S-matrix detects transparency and admits inversion and orthogonal factorization.
#check HigherCenter.doubleSlide_eq_framedS
#check HigherCenter.complex_transparent_iff
#check Pairing.column_orthogonality
#check Pairing.inversion
#check Pairing.factorization_iff
#check Pairing.matrix_kronecker

/-! ## Monoidal bimodules over two braided monoidal categories -/

-- Tensoring need only be right exact and linear on each side.
#check TensorCategory.finiteColimits_center
#check MonoidalBimodule.exists_reversed
#check MonoidalBimodule.restriction_isEquivalence
#check MonoidalBimodule.comparison
