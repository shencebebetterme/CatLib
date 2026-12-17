/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Unitary.Basic
public import CatLib.TwoCategory.StateSum.Unitary.Braided
public import CatLib.TwoCategory.StateSum.Unitary.Deloop
public import CatLib.TwoCategory.StateSum.Unitary.Embedding
public import CatLib.TwoCategory.StateSum.Unitary.Functors
public import CatLib.TwoCategory.StateSum.Unitary.Gray
public import CatLib.TwoCategory.StateSum.Unitary.Norm
public import CatLib.TwoCategory.StateSum.Unitary.Scalar

/-! # Q-system completion for C* 2-categories

Quan Chen, Roberto Hernández Palomares, Corey Jones and David Penneys (2021). [Source](https://arxiv.org/abs/2105.12010)

Construct unitary braided loop categories and prove norm estimates for composing and reflecting 2-cells.

[Paper 110 · scope and proofs](../../docs/papers/StateSum.md#p110)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check TwoCategory.DaggerBicategory.horizontal_dagger
#check TwoCategory.DaggerBicategory.reverse
#check TwoCategory.DaggerBicategory.adjunctionEquiv
#check TwoCategory.DaggerBicategory.adjoints_iff
#check TwoCategory.DaggerBicategory.endUnitary
#check TwoCategory.CStarBicategory.norm_horizontal_le
#check TwoCategory.CStarBicategory.horizontal_double_norm
#check TwoCategory.DaggerPseudofunctor.comp
#check TwoCategory.UnitaryTransformation.comp
#check TwoCategory.UnitaryTransformation.adjoint
#check TwoCategory.deloop_unitary
#check TwoCategory.endUnitaryFusion
#check TwoCategory.Gray.MonoidStructure.braiding_unitary
#check TwoCategory.Gray.IsFusion.unitaryBraidedOmega
#check TwoCategory.Gray.Braided.unitary_iff
#check TwoCategory.Gray.Braided.unitary_deloop
#check CatLib.CStarCategory.mapEndStar
#check CatLib.CStarCategory.norm_map_le
#check CatLib.CStarCategory.norm_map_eq
#check TwoCategory.Unitary.Line.cstarBicategory
#check TwoCategory.Unitary.Line.double
#check TwoCategory.Unitary.Line.embed_dagger
#check TwoCategory.Unitary.Line.tensor_dagger
#check TwoCategory.Unitary.Line.unitaryEquiv
#check TwoCategory.Unitary.Line.simplex_reverse
