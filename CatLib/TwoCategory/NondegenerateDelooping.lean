/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.IdempotentCompletion
public import CatLib.TwoCategory.Classification.SVectNondegenerate
public import CatLib.CategoryTheory.Bicategory.Presemisimple.EndSimple
public import CatLib.CategoryTheory.Bicategory.ConjugateLoop
public import CatLib.TwoCategory.StateSum.Strictification.Deloop
public import CatLib.TwoCategory.WittStrings
public import CatLib.FusionCategory.Witt.SuperPresentation
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Insert
public import Mathlib.Order.Defs.LinearOrder

@[expose] public section
/-! # Deloopings of nondegenerate braided fusion categories over super vector spaces -/

universe u

open CategoryTheory Bicategory MonoidalCategory DouglasReutter CatLib.TensorCategory

namespace CatLib.TwoCategory.Delooping

variable {k : Type u} [Field k] (A : SVectNondegenerate k)

noncomputable instance carrierRightRigid : RightRigidCategory A.carrier :=
  A.isFusion.rigid.some.toRightRigidCategory

end CatLib.TwoCategory.Delooping
