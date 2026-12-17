/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Gray.External.Basic
public import CatLib.TwoCategory.Gray.External.Linear
public import CatLib.TwoCategory.Gray.External.Transformation
public import CatLib.TwoCategory.Morita.Ordered.Reconstruction

/-! # Finite Semisimple Module 2-Categories

Thibault D. Décoppet (2021). [Source](https://arxiv.org/abs/2107.11037)

Construct external actions and reconstruct a reflective ordered module from the internal end of its generator.

[Paper 91 · scope and proofs](../../docs/papers/HigherAlgebra.md#p91)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Gray.External.regular
#check Gray.External.Bimodule.multiply
#check Gray.External.LeftAction.orbit
#check Gray.External.Linear.obj_eq_orbit
#check Gray.External.Transformation.id
#check Gray.External.Modification.comp
#check Gray.Ordered.Reflection.represents
#check Gray.Ordered.Reflection.internalEnd
#check Gray.Ordered.Reflection.reconstruction
#check Gray.Ordered.Reflection.ofAlgebra
