/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:59:37 +08:00
-/
module

import CatLib.FusionCategory.Grading.CrossedExtensionReindex
import Mathlib.Algebra.Group.Shrink

/-! A large grading group may be replaced by its small copy while keeping
the given marking of the neutral component. -/

open CategoryTheory CatLib CatLib.BraidedCrossedExtension
open scoped Classical
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {H : Type (u+2)} [Group H] [Finite H]
    (X : BraidedCrossedExtension k H C)

example : X.IsEquivalent
    ((X.reindex (Shrink.mulEquiv : Shrink.{u} H ≃* H)).reindex Shrink.mulEquiv.symm) :=
  X.isEquivalent_reindex_symm _

example :
    let t : Shrink.{u} H ≃* H := Shrink.mulEquiv
    letI : Finite (Shrink.{u} H) := Finite.of_equiv H t.symm.toEquiv
    reindexEquiv k C t X.classOf = (X.reindex t).classOf :=
  by
    let t : Shrink.{u} H ≃* H := Shrink.mulEquiv
    let : Finite (Shrink.{u} H) := Finite.of_equiv H t.symm.toEquiv
    exact X.reindexEquiv_apply t
