/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TannakianRecovery
public import CatLib.TensorCategory.Crossed.TwistedLocalCharges
public import CatLib.TensorCategory.Deequivariantization.Representation

/-! # Galois extensions of braided tensor categories and braided crossed G-categories

Michael Müger (2004). [Source](https://arxiv.org/abs/math/0209093v2)

Recover a braided fusion category from the crossed braiding obtained by de-equivariantizing along Rep(G).

[Paper 62 · scope and proofs](../../docs/papers/Symmetry.md#p62)
-/

open CatLib

-- Theorem 3.20. The Galois algebra is the image of the function algebra
-- in the given Tannakian subcategory. Twisted locality gives the grading.
#check GaloisAlgebra.existsUnique_twistedLocal
#check Deequivariantization.recovery
#check Deequivariantization.exists_crossed_recovery
