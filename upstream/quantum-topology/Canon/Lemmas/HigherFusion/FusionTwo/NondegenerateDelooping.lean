/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Bicategory.IdempotentCompletion
public import Canon.HigherFusion.FusionTwo.Classification.SVectNondegenerate
public import Canon.Lemmas.Bicategory.Presemisimple.EndSimple
public import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
public import Canon.Lemmas.DouglasReutter.Strictification.Deloop
public import Canon.Lemmas.ShortProofs.HigherFusion.WittStrings
public import Canon.Lemmas.TensorCat.WittGroup.SuperPresentation
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Order.Defs.LinearOrder

@[expose] public section
/-! # Deloopings of nondegenerate braided fusion categories over super vector spaces -/

universe u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter TensorCat

namespace HigherFusion.Delooping

variable {k : Type u} [Field k] (A : SVectNondegenerate k)

noncomputable instance carrierRightRigid : RightRigidCategory A.carrier :=
  A.isFusion.rigid.some.toRightRigidCategory

end HigherFusion.Delooping
