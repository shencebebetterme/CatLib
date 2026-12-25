/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:34:37 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # Normalized representatives and literal products -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable (k : Type*) [CommRing k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [LeftRigidCategory C] [RigidCategory D]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  {F : C ⥤ D} [F.Monoidal] (p : HopfDouble.Relative F) (A E : RelativeCenter F)

example (n : ℕ) (hn : 0 < n) (x : (DavydovYetter.Bar.complex k p A E).homology n) :
    ∃ f : DavydovYetter.Bar.cycles k p A E n,
      DavydovYetter.Bar.OneProduct k p A n E f ∧ DavydovYetter.Bar.classOf k p A E n f = x := by
  obtain ⟨f, hf, e⟩ := DavydovYetter.Bar.unitInputs_representative k p A E n x
  exact ⟨f, (DavydovYetter.Bar.oneProduct_iff_unitInputs k p A E n hn f).mpr hf, e⟩

#print axioms CatLib.Bar.extendAt_d
#print axioms CatLib.Bar.yonedaLift
#print axioms CatLib.Bar.liftMap_comp
#print axioms DavydovYetter.Bar.product_formula
#print axioms DavydovYetter.Bar.productCycle_apply
#print axioms DavydovYetter.Bar.yoneda_classOf
#print axioms DavydovYetter.Bar.productCycle_assoc
#print axioms DavydovYetter.Bar.dimensionShift_apply
#print axioms DavydovYetter.Bar.oneProduct_mod_boundary
#print axioms DavydovYetter.Bar.normalized_representative
#print axioms DavydovYetter.Bar.read_unitInputs_iff
#print axioms DavydovYetter.Bar.oneProduct_iff_unitInputs
#print axioms DavydovYetter.Bar.unitInputs_representative
#print axioms DavydovYetter.Bar.unit_counterexample
#print axioms DavydovYetter.Bar.cochainProduct_apply
#print axioms DavydovYetter.Bar.cochainProduct_d
#print axioms DavydovYetter.Bar.cochainProduct_assoc
#print axioms DavydovYetter.Bar.cochainProduct_one
#print axioms DavydovYetter.Bar.one_cochainProduct
#print axioms DavydovYetter.Bar.yoneda_one
#print axioms DavydovYetter.Bar.one_yoneda
#print axioms DavydovYetter.Bar.yoneda_assoc
#print axioms DavydovYetter.Bar.xi_scalarAction
#print axioms DavydovYetter.Bar.scalarAction_one
#print axioms DavydovYetter.Bar.scalarAction_assoc
#print axioms DavydovYetter.Bar.scalarAction_d
#print axioms DavydovYetter.Bar.scalarClass_classOf
#print axioms DavydovYetter.Bar.scalarClass_one
#print axioms DavydovYetter.Bar.scalarClass_assoc
#print axioms DavydovYetter.Bar.graded_commutative
#print axioms DavydovYetter.Bar.cochainCup_apply
#print axioms DavydovYetter.Bar.cup_classOf
#print axioms DavydovYetter.Bar.cup_commutative
#print axioms DavydovYetter.Bar.toExt_productCycle
#print axioms DavydovYetter.Bar.ordinaryExtEquiv
