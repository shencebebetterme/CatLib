/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:33:38 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # Change the source resolution over an arbitrary commutative ring -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

example {C D : Type*} [Category* C] [Category* D] [Abelian C] {U : C ⥤ D}
    [U.PreservesEpimorphisms] [U.PreservesMonomorphisms] (k : Type*) [CommRing k]
    [Linear k C] {P Q : Augmented C} (p : P.Resolves U) (q : Q.Resolves U)
    (e : P.obj 0 ≅ Q.obj 0) (Y : C) (n : ℕ) :
    (Q.complex k Y).homology n ≃ₗ[k] (P.complex k Y).homology n :=
  Augmented.resolutionEquiv k p q e Y n

#print axioms IsProjectiveRelativeTo.biprod_iff
#print axioms IsProjectiveRelativeTo.iff_split_counit
#print axioms IsProjectiveRelativeTo.iff_retract_free
#print axioms IsProjectiveRelativeTo.iff_hom_exact
#print axioms CatLib.Bar.resolution
#print axioms CatLib.Bar.relativeExt
#print axioms Augmented.Resolves.lifting
#print axioms Augmented.Lifting.homotopyAt
#print axioms Augmented.resolutionEquiv
#print axioms Augmented.yoneda_classOf
#print axioms Augmented.yonedaLinear
#print axioms Augmented.identity_yoneda
#print axioms Augmented.yoneda_identity
#print axioms Augmented.yoneda_assoc
#print axioms Augmented.zeroEquiv
#print axioms Augmented.zeroClass_comp
#print axioms Augmented.Resolves.shortExact
#print axioms Augmented.Resolves.toExtension_injective
#print axioms Augmented.Resolves.extClass_mem_range
#print axioms Augmented.dimensionShift
#print axioms Augmented.dimensionShift_apply
#print axioms Augmented.Resolves.absolute
#print axioms Augmented.Resolves.absoluteEquiv
#print axioms IsProjectiveRelativeTo.iff_projective
#print axioms CatLib.Bar.ordinaryExtOfProjectives
#print axioms CatLib.Bar.ordinaryExtEquiv
#print axioms Augmented.Resolves.absolute_yoneda
#print axioms ComonadExact.iff_factor
#print axioms ComonadExact.allowable
#print axioms ComonadExact.of_allowable
#print axioms ComonadExact.exact
#print axioms Augmented.comonad_iff_relative
#print axioms Augmented.ComonadResolves.comparison
