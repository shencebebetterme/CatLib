/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Generator
public import CatLib.TwoCategory.LocalEquivalence
public import CatLib.TwoCategory.Modules.Embedding
public import CatLib.TwoCategory.Modules.Generator
public import CatLib.TwoCategory.Modules.Presentation
public import CatLib.TwoCategory.Modules.Regular
public import CatLib.TwoCategory.Modules.Semisimple
public import CatLib.TwoCategory.Reconstruction
public import CatLib.TwoCategory.SumCondensation
public import CatLib.TwoCategory.TwoVect.Sums

/-! # Multifusion Categories and Finite Semisimple 2-Categories

Thibault D. Décoppet (2020). [Source](https://arxiv.org/abs/2012.15774)

Construct a generator and prove the comparison at any generator is locally an equivalence.

[Paper 88 · scope and proofs](../../docs/papers/Higher.md#p88)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check DirectSum.condensation
#check exists_multifusion_generator
#check simple_generates
#check TwoVect.generates_iff_rank_pos
#check ModCat.regularEnd
#check ModCat.locallyFiniteSemisimple
#check ModCat.exists_algebra_presentation
#check ModCat.regular_condenses
#check ModCat.regular_generates
#check ModCat.connected
#check ModCat.condensationEmbedding
#check ModCat.orbitIso
#check Comparison.locallyEquivalent
#check Comparison.reconstruction
