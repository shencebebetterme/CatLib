/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenter
public import CatLib.TensorCategory.Module.FullCenter
public import CatLib.TensorCategory.Module.FullCenterMorita

/-! # Centre of an algebra

Alexei Davydov (2010). [Source](https://arxiv.org/abs/0908.1250v2)

Construct the full center of an algebra and prove invariance under module equivalence.

[Paper 16 · scope and proofs](../../docs/papers/Morita.md#p16)
-/

open CatLib

-- Proposition 4.1 and Corollary 6.3. The universal central map defines
-- a commutative algebra in the center, invariant under module equivalence.
#check FullCenter.ofFusion
#check FullCenter.homEquiv
#check FullCenter.moritaAlgebraIso
#check FullCenter.algebraIso_of_morita
