/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 20:01:19 +08:00
-/
module

public import CatLib.TwoCategory.Pointed

/-! # Pointed fusion 2-categories and finite gauge theory -/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## Graded 2-vector spaces -/

-- Delta objects are simple and invertible. Convolution gives their multiplication.
#check GradedTwoVect.matrixEquivalence
#check GradedTwoVect.simple_iff_delta
#check GradedTwoVect.simple_iff_invertible
#check GradedTwoVect.convolution_delta
#check GradedTwoVect.rank_convolution

/-! ## Fourth cohomology and flux -/

-- The scalar pentagonator satisfies the cocycle condition. Changes of gauge act by coboundaries.
#check Pointed.Pentagon.coherent_iff
#check Pointed.Pentagon.MonoidalBiequivalence.ofCoboundary
#check Pointed.Pentagon.classification

-- Transgression supplies the cocycle in a flux sector of the higher double.
#check Pointed.transgress_cocycle
#check Pointed.transgress_gauge
#check Pointed.HigherDouble

/-! ## Boundaries and examples -/

-- Induction constructs simple sectors. Boundary data determine their rank.
#check Pointed.Rep.exists_induced_of_simple
#check Pointed.Boundary.sector
#check Pointed.Boundary.simple
#check Pointed.Boundary.rank

-- Compare the cyclic, Klein four and permutation examples and transport across a wall.
#check Pointed.Binary.boundary_iff
#check Pointed.Walls.permutation_transport
#check Pointed.Examples.simple_sectors
#check Pointed.Examples.ranks
