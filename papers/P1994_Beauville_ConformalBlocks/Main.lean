/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.HandleFormula
public import CatLib.ModularFunctor.HandleBlocks

/-! # Conformal blocks, fusion rules and the Verlinde formula

Arnaud Beauville (1994). [Source](https://arxiv.org/abs/alg-geom/9405001v1)

Compute categorical block dimensions for every genus and ordered list of boundary labels using the spectrum of handle insertion.

[Paper 66 · scope and proofs](../../docs/papers/Topology.md#p66)
-/

open CatLib CatLib.FusionCenter CatLib.ModularFunctor

-- Propositions 5.9 and 6.3. The handle insertion is diagonal in the
-- character basis. Its vacuum multiplicity is the surface block dimension.
#check hopf_handle_value
#check handleMatrix_diagonal
#check handle_label_diagonal
#check handle_vacuum_formula
#check fusionMatrix_handleObject
#check fusionMatrix_surfaceObject
#check surfaceBlock_verlinde
