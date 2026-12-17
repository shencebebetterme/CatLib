/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.GaloisParity
public import CatLib.Modular.GaloisPermutation

/-! # Remarks on Galois symmetry in rational conformal field theories

A. Coste and T. Gannon (1994). [Source](https://doi.org/10.1016/0370-2693(94)91226-2)

Compute signed Galois permutations and the resulting parity constraint on modular invariants.

[Paper 06 · scope and proofs](../../docs/papers/Modular.md#p06)
-/

open CatLib CatLib.FusionCenter

-- An automorphism permutes the characters. For `s = S / δ`, the
-- corresponding columns satisfy `σ (s i a) = ε a * s i (π a)`.
#check ModularDatum.galois_columns
#check ribbon_galois_signed_permutation
-- Every nonzero coupling in a natural modular invariant joins equal signs.
#check ribbon_galois_parity
