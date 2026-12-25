/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:33:38 +08:00
-/
import papers.P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra.Main

/-! # Linear Yoneda realization in every positive degree -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

example {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
    {U : C ⥤ D} {L : D ⥤ C} (a : L ⊣ U) [U.Additive] [U.Faithful]
    [U.PreservesMonomorphisms] [U.PreservesEpimorphisms] (k : Type*) [CommRing k]
    [Linear k C] (Z W : C) (n : ℕ) :
    letI := YonedaExtSucc.group a k Z W n
    letI := YonedaExtSucc.scalars a k Z W n
    YonedaExtSucc U Z W n ≃ₗ[k] CatLib.Bar.relativeExt a Z k W (n+1) :=
  YonedaExtSucc.linearEquiv a k Z W n

#print axioms AllowableExact
#print axioms AllowableExact.extensionClass
#print axioms AllowableExact.toExtension_class
#print axioms AllowableExact.exists_extensionClass
#print axioms AllowableExact.extensionClass_eq_zero
#print axioms AllowableExact.diagram_iff_class
#print axioms AllowableExact.splice_zero_iff_pullback
#print axioms AllowableExact.splice_zero_iff_pushout
#print axioms AllowableExact.splice_ne_zero_left
#print axioms AllowableExact.splice_ne_zero_right
#print axioms AllowableExact.long_exact
#print axioms AllowableExact.connect_yoneda
#print axioms AllowableExact.postConnect_apply
#print axioms AllowableExact.post_long_exact
#print axioms AllowableExact.shiftEquiv
#print axioms AllowableExact.quotientEquiv
#print axioms ExtensionPath.eta_eq_iff
#print axioms YonedaExtSucc.etaEquiv
#print axioms YonedaExtSucc.etaEquiv_splice
#print axioms YonedaExtSucc.linearEquiv
#print axioms YonedaExtSucc.realizes_add
#print axioms YonedaExtSucc.realizes_smul
#print axioms ExtensionPath.comparison_iff_eta
#print axioms ExtensionPath.exists_comparison
#print axioms ExtensionPath.ordinary
#print axioms minimal_iff_essential
#print axioms exists_relativeCover
#print axioms IsRelativeCover.retract
#print axioms IsRelativeCover.exists_iso
#print axioms IsRelativeCover.iso_minimal_summand
#print axioms IsRelativeCover.finrank_hom
#print axioms IsRelativeCover.indecomposable
#print axioms IsRelativeCover.of_free_summand
#print axioms IsRelativeCover.kernelEquiv
