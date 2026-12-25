/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:33:38 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # Relative Ext for a right exact functor from a finite source -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

example (k : Type*) [Field k] {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D] [Abelian C] [Linear k C]
    [FiniteAbelianCategory k C] [LeftRigidCategory C] [Abelian D] [RigidCategory D]
    [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [PreservesFiniteColimits F]
    (A B : RelativeCenter F) (n : ℕ) :
    CatLib.Bar.relativeExt (HopfDouble.finiteRelative k F).adjunction A k B n ≃ₗ[k]
      (DavydovYetter.Bar.complex k (HopfDouble.finiteRelative k F) A B).homology n :=
  DavydovYetter.Bar.finiteRelativeExtEquiv A B k n

#print axioms forgetSplitting
#print axioms injective_term
#print axioms Multilinear.comparisonIso
#print axioms Multilinear.cohomologyEquiv
#print axioms DavydovYetter.Bar.relativeExtEquiv
#print axioms DavydovYetter.Bar.finiteRelativeExtEquiv
#print axioms DavydovYetter.Bar.cohomologyEquiv_classOf
#print axioms DavydovYetter.Bar.iteratedCoendEquiv
#print axioms DavydovYetter.Bar.coend_differential
#print axioms DavydovYetter.Bar.projectRight
#print axioms DavydovYetter.Bar.projectLeft
#print axioms DavydovYetter.Bar.toUnit
#print axioms DavydovYetter.Bar.fromUnit
#print axioms DavydovYetter.Bar.read_projection
#print axioms DavydovYetter.Bar.barDualityIso
#print axioms DavydovYetter.Bar.xiIso
#print axioms DavydovYetter.Bar.xi_apply
#print axioms DavydovYetter.Bar.homologyMap_xi
#print axioms DavydovYetter.Bar.toExtension_injective
#print axioms DavydovYetter.Bar.extClass_mem_range
#print axioms DavydovYetter.Bar.first_vanishing
#print axioms DavydovYetter.Bar.finite_first_vanishing
#print axioms DavydovYetter.Bar.derivationCohomologyEquiv
#print axioms DavydovYetter.Bar.derivation_eq_zero
#print axioms DavydovYetter.Bar.exists_cover
#print axioms DavydovYetter.Bar.finrank_first
#print axioms DavydovYetter.Bar.finrank_higher
#print axioms DavydovYetter.Bar.finrank_trivial
#print axioms DavydovYetter.Bar.finrank_second
#print axioms DavydovYetter.Bar.pull_apply
#print axioms DavydovYetter.Bar.long_exact
#print axioms DavydovYetter.Bar.connect_bijective
#print axioms DavydovYetter.Bar.extensionCycle_apply
#print axioms DavydovYetter.Bar.connect_yoneda
#print axioms DavydovYetter.Bar.connectCycle_apply
