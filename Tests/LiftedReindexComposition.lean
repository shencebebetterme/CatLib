/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:56:11 +08:00
-/
module

import CatLib.FusionCategory.Grading.LiftedTwistChange

/-! # Independence of the comparison for successive small group models -/

open CategoryTheory CatLib CatLib.LiftedExtension
attribute [local instance] Abelian.hasFiniteBiproducts
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {G : Type (u+1)} [Group G] {H K : Type u} [Group H] [Group K] [Finite K]
    {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]
    (E F : LiftedExtension L) (e : H ≃* G) (i : K ≃* H)

example :
    (((E.reindex e).reindex i).change (reindexIso L e i)).classOf =
      (E.reindex (i.trans e)).classOf :=
  E.reindex_trans_classOf e i

example (nd : IsMugerNondegenerate C)
    (ξ : groupCohomology (trivialAssociatorCoefficients K kˣ) 3) :
    IsTwist ξ (((E.reindex e).reindex i).change (reindexIso L e i))
        (((F.reindex e).reindex i).change (reindexIso L e i)) ↔
      IsTwist ξ ((E.reindex e).reindex i) ((F.reindex e).reindex i) :=
  isTwist_change_iff nd (reindexIso L e i) ξ _ _

#print axioms CatLib.LiftedExtension.reindex_trans_classOf
#print axioms CatLib.LiftedExtension.isTwist_change_iff
#print axioms CatLib.LiftedExtension.isTwist_reindex_trans_iff
