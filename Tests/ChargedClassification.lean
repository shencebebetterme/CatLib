/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:11:26 +08:00
-/
import CatLib.FusionCategory.Grading.ChargedClassification

/-! The comparison retains the actual components, crossings and marking. -/

open CategoryTheory CatLib CatLib.FusionGrading
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    {B : Type (u+1)} [Category.{u} B] [BraidedFusionCategory k B]
    (X Y : ChargedExtension k G B) (E F : BraidedCrossedExtension k G B)

example : ∃ X : ChargedExtension k G B, X.Realizes E := ChargedExtension.exists_extract E

example (h : X.Realizes E) (w : Y.Realizes F) :
    E.IsEquivalent F ↔ ∃ j : X.fixed.2.products.ProductIso Y.fixed.2.products,
      j.Intertwines X.fixed.2.associator.val Y.fixed.2.associator.val ∧ j.PreservesCharge X.charge Y.charge :=
  h.equivalent_iff w

example (h : X.Realizes E) : X.fixed.realize.classOf = E.markedModel.classOf := h.forget

variable [CharZero k]

example : ChargedExtension.classesEquiv k G B X.classOf = E.classOf ↔
    ∃ r : X.fixed.2.system.Realization E.total.grading,
      PreservesHalfBraiding.Over r.functor X.fixed.2.neutralFunctor E.inclusion X.half E.markedHalf :=
  X.classesEquiv_eq_iff E

example : (ChargedExtension.classesEquiv k G B).symm E.classOf = X.classOf ↔ X.Realizes E :=
  X.classesEquiv_symm_eq_iff E
