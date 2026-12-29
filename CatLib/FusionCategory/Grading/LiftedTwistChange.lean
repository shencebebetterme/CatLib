/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:53:48 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedReindexComposition
public import CatLib.FusionCategory.Grading.LiftedTwist

/-! # Changing the identification of a lifted extension

A monoidal isomorphism of the prescribed lifts acts only on the
identification with the categorical action. It commutes with twisting
the reassociation of the same homogeneous pieces.
-/

@[expose] public section
noncomputable section
namespace CatLib.LiftedExtension
open CategoryTheory PicardModule FusionGrading PicardMultiplication
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {L D : Discrete G ⥤ BraidedAut k C} [L.Monoidal] [D.Monoidal]
    (nd : IsMugerNondegenerate C) (η : L ≅ D) [η.hom.IsMonoidal]

namespace Presentation
variable {nd} (M : Presentation nd L)

/-- Keep the charged products, changing their identification with the lift. -/
def changeLift : Presentation nd D where
  base := M.base
  actionIso := η.symm ≪≫ M.actionIso
  compatible := by
    let := monoidal k C nd
    let := boundaryMonoidal k C nd
    let := M.base.positive.actionMonoidal nd M.base.fixed.2.associator.property.1
    let : M.actionIso.hom.IsMonoidal := M.compatible
    exact inferInstanceAs (NatTrans.IsMonoidal (η.inv ≫ M.actionIso.hom))

omit [Finite G] in
theorem realizes_change (a : M.base.fixed.2.products.CoherentReassociation)
    {E : LiftedExtension L}
    (h : (a.charged M.base.positive).RealizesLift M.twist E) :
    (a.charged M.base.positive).RealizesLift (M.changeLift η).twist (E.change η) := by
  exact ChargedExtension.RealizesLift.change (X := a.charged M.base.positive)
    (E := E.extension) (y := E.lift) nd M.actionIso (M.changeLift η).actionIso
    M.compatible (M.changeLift η).compatible η inferInstance h (by
      change η ≪≫ η.symm ≪≫ M.actionIso = M.actionIso
      simp)

end Presentation

include nd in
/-- A change of the prescribed lift preserves and reflects the geometric
twist relation of classes of marked crossed extensions. -/
theorem isTwist_change_iff (ξ : groupCohomology (trivialAssociatorCoefficients G kˣ) 3)
    (E F : LiftedExtension L) :
    IsTwist ξ (E.change η) (F.change η) ↔ IsTwist ξ E F := by
  obtain ⟨M,h⟩ := Presentation.exists_of_lift nd E
  obtain ⟨z,hz,rfl⟩ := exists_associatorCocycle_of_class ξ
  let N := M.changeLift η
  let a := M.base.fixed.2.associator
  have hn : N.base.RealizesLift N.twist (E.change η) := M.realizes_change η a h
  have p := M.realizes_change η (a.twist hz) ((a.twist hz).realizesLift M.base.positive M.twist)
  have w := N.vadd_of_realizes hn hz
  let t := a.twist hz
  let U := t.realizeLift M.base.positive M.twist
  have c : (t.realizeLift N.base.positive N.twist).classOf = (U.change η).classOf :=
    classOf_eq_iff.mpr (((t.realizesLift N.base.positive N.twist).equivalent_iff p).mpr
      ((p.equivalent_iff p).mp (IsEquivalent.refl _)))
  rw [← M.vadd_iff,← N.vadd_iff,M.vadd_of_realizes h hz,w]
  exact (congrArg (· = (F.change η).classOf) c).to_iff.trans
    (classOf_eq_iff.trans ((U.isEquivalent_change_iff F η).trans classOf_eq_iff.symm))

include nd in
/-- Testing a twist after a composite change of labels gives the same
result as testing it on the two successive restrictions. -/
theorem isTwist_reindex_trans_iff {G H : Type*} [Group G] [Group H]
    {K : Type u} [Group K] [Finite K] {L : Discrete G ⥤ BraidedAut k C} [L.Monoidal]
    (e : H ≃* G) (i : K ≃* H) (ξ : groupCohomology (trivialAssociatorCoefficients K kˣ) 3)
    (E F : LiftedExtension L) :
    IsTwist ξ ((E.reindex e).reindex i) ((F.reindex e).reindex i) ↔
      IsTwist ξ (E.reindex (i.trans e)) (F.reindex (i.trans e)) := by
  obtain ⟨M,_⟩ := Presentation.exists_of_lift nd (E.reindex (i.trans e))
  rw [← isTwist_change_iff nd (reindexIso L e i),← M.vadd_iff,← M.vadd_iff,
    reindex_trans_classOf,reindex_trans_classOf]

end CatLib.LiftedExtension
