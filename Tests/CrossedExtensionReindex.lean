/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:59:37 +08:00
-/
module

import CatLib.FusionCategory.Grading.LiftedReindex
import Mathlib.Algebra.Group.Shrink

/-! A large grading group may be replaced by its small copy while keeping
the neutral marking and its comparison with a prescribed lift. -/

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

section PrescribedLift

variable {G : Type (u+1)} [Group G] [Finite G]
    (L : Discrete G ⥤ BraidedAut k C) [L.Monoidal] (E F : LiftedExtension L)
    (e : Shrink.{u} G ≃* G)
local notation "R" => Discrete.monoidalFunctor (MulEquiv.toMonoidHom e) ⋙ L

local instance : Finite (Shrink.{u} G) := Finite.of_equiv G Shrink.mulEquiv.symm.toEquiv

example (a : Shrink.{u} G) :
    (E.reindex e).lift.iso a = E.lift.iso (e a) :=
  E.reindex_iso e a

example : Nonempty (LiftedExtension (R)) ↔ Nonempty (LiftedExtension L) :=
  LiftedExtension.nonempty_reindex_iff L e

example : (E.reindex e).classOf = (F.reindex e).classOf ↔ E.IsEquivalent F :=
  (E.reindex_classOf_iff F e).trans LiftedExtension.classOf_eq_iff

example :
    ∃ f : LiftedExtension.Classes L ≃ LiftedExtension.Classes (R),
      ∀ X : LiftedExtension L, f X.classOf = (X.reindex e).classOf :=
  ⟨LiftedExtension.reindexEquiv L e,fun X => X.reindexEquiv_apply e⟩

end PrescribedLift

#print axioms CatLib.LiftedExtension.reindexEquiv
