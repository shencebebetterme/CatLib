/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Finiteness.ConjugateDimension
public import CatLib.FusionCategory.Finiteness.WeaklyIntegral
public import CatLib.FusionCategory.Indicators.GlobalCodegreeMoments

/-! # Remarks on global dimensions of fusion categories

Victor Ostrik (2018). [Source](https://arxiv.org/abs/1804.08761)

At fixed intrinsic dimension, families admitting pseudo-unitary conjugates have finitely many tensor-equivalence classes.

[Paper 56 · scope and proofs](../../docs/papers/Classification.md#p56)
-/

open CatLib CatLib.FusionCenter

-- Theorem 3.1.1 for distinct one-dimensional characters.
-- Theorem 5.1.1 for a family admitting
-- pseudo-unitary conjugates, with the intrinsic global dimension fixed.
#check reciprocal_square_first_moment
#check pseudoUnitary_conjugate_iff_dimension
#check boundedFusionTables_finite
#check bounded_tables_of_conjugate_dimension
#check finite_tensor_family_of_conjugate_dimension
