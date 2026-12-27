/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 20:01:54 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CategoricalBurnside
public import CatLib.FusionCategory.Grading.DeligneSolvable
public import CatLib.FusionCategory.Grading.PrimePowerCenter
public import CatLib.FusionCategory.Grading.PrimePowerNilpotence
public import CatLib.FusionCategory.Grading.DimensionFourIsing
public import CatLib.FusionCategory.Grading.PrimeSquareTransfer
public import CatLib.FusionCategory.Grading.SmallRank

/-! # Classification by dimension and categorical Burnside theory -/

open CatLib

/-! ## Prime powers -/

-- Prime dimension forces pointedness. A nontrivial prime power gives a prime grading.
#check FusionGrading.pointed_of_prime_globalFPDim_of_charZero
#check FusionGrading.exists_prime_grading_of_charZero
#check cyclicallyNilpotent_of_primePower
#check nilpotent_of_primePower

-- For integral input, pass to the center and find a symmetric subcategory.
#check FusionCenter.integral_center
#check FusionCenter.nilpotent_center_of_primePower
#check FusionCenter.exists_symmetric_center_of_primePower
#check FusionCenter.groupTheoretical_of_prime_or_prime_square

/-! ## Prime squares and the Ising exception -/

-- At an odd prime square every simple is invertible. Dimension four admits an Ising exception.
#check FusionGrading.simple_sq_of_prime_square_of_charZero
#check FusionGrading.pointed_of_odd_prime_square_of_charZero
#check FusionGrading.isingTable_of_four_nonpointed
#check FusionGrading.prime_square_classification_of_charZero

-- Over ℂ the nonpointed case gives a linear monoidal equivalence with a Tambara–Yamagami model.
#check FusionGrading.isingEquivalence_of_four_nonpointed
#check FusionGrading.prime_square_classification

/-! ## Two primes and small rank -/

-- A dimension supported on two primes forces solvability.
#check integral_or_binary_grading
#check solvable_of_two_prime_dimension
#check exists_nontrivial_invertible_of_two_prime_dimension
#check CatLib.TensorCategory.IsDeligneProduct.solvable
#check CatLib.TensorCategory.IsDeligneProduct.weaklyGroupTheoretical

-- If the center has no nontrivial invertibles the grading group is perfect.
-- A solvable grading group must then be trivial, in particular below rank 60.
#check grading_commutator_eq_top_of_center
#check trivial_grading_of_solvable_of_center
#check trivial_grading_of_rank_lt_sixty
