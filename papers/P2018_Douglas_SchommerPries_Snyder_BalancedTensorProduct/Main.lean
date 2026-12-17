/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Module.FiniteRelativeDeligne
public import CatLib.TensorCategory.Module.RelativeDeligneAlgebra
public import CatLib.TensorCategory.Module.RelativeDeligneExact

/-! # The balanced tensor product of module categories

Christopher L. Douglas, Christopher Schommer-Pries and Noah Snyder (2018). [Source](https://arxiv.org/abs/1406.4204v3)

Construct finite balanced Deligne products and prove exactness under the stated module hypotheses.

[Paper 15 · scope and proofs](../../docs/papers/Morita.md#p15)
-/

open CatLib

-- Theorem 3.3 (1)–(3). The finite product is realized by bimodules.
-- The universal pairing is exact in each variable.
#check RelativeDeligneTensorProduct.exists_finite_bimoduleModel
#check LeftActionModules.bimoduleComparison
#check RelativeDeligneTensorProduct.finiteAbelian
#check RelativeDeligneTensorProduct.exterior_biexact
