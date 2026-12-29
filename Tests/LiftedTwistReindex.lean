/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:58:27 +08:00
-/
import CatLib.FusionCategory.Grading.LiftedTwistReindex

/-! # Reindexing the fixed-lift classification -/

open CategoryTheory CatLib
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u
variable {k G H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [Group G] [Finite G] [Group H] [Finite H]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (nd : IsMugerNondegenerate C) (E : LiftedExtension D) (e : H ≃* G)

-- The coordinates defined by the same base point commute with relabelling.
example (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3) :
    LiftedExtension.reindexEquiv D e (E.classification nd ξ) =
      (E.reindex e).classification nd (scalarPullbackEquiv kˣ e 3 ξ) := by
  obtain ⟨F,h⟩ := Quotient.exists_rep (E.classification nd ξ)
  rw [← h,LiftedExtension.reindexEquiv_apply]
  exact ((E.reindex e).classification_apply nd (F.reindex e) _).mpr
    ((E.isTwist_reindex_iff nd F e ξ).mpr ((E.classification_apply nd F ξ).mp h.symm)) |>.symm

#print axioms CatLib.LiftedExtension.isTwist_reindex_iff
