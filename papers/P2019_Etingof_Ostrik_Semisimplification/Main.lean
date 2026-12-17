/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceRadical
public import CatLib.CategoryTheory.Semisimple.TraceQuotient
public import CatLib.TensorCategory.Pivotal.Semisimplification
public import CatLib.TensorCategory.Pivotal.TraceIdeal

/-! # On semisimplification of tensor categories

Pavel Etingof and Victor Ostrik (2019). [Source](https://arxiv.org/abs/1801.04409v4)

Classify the simples in the abelian semisimplification and characterize when the result is fusion.

[Paper 49 · scope and proofs](../../docs/papers/Foundations.md#p49)
-/

open CategoryTheory CatLib

-- Compute the ideal on summands before identifying the quotient's simples.
#check CyclicTrace.mem_radical_iff_components
#check CyclicTrace.mem_radical_iff
#check negligible_iff_entries
#check PivotalStructure.radical_tensor
#check PivotalStructure.tensor_radical
#check CyclicTrace.generators
#check CyclicTrace.simpleEquiv
#check CyclicTrace.simpleRepIso
#check CyclicTrace.gradedEquivalence
#check PivotalStructure.semisimplification
#check PivotalStructure.semisimplification_semisimple
#check PivotalStructure.semisimplification_fusion_iff
