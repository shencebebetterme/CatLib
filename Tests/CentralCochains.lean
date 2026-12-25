/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:32:15 +08:00
-/
import papers.P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology.Main

/-! # Central maps, first cohomology and multifusion rigidity -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

section
variable (k : Type*) [CommRing k] {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] [LeftRigidCategory C] [RightRigidCategory D]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  {F : C ⥤ D} [F.Monoidal] (p : HopfDouble.Relative F)

example (A B : RelativeCenter F) :
    (A ⟶ B) ≃ₗ[k] (DavydovYetter.Bar.complex k p A B).homology 0 :=
  DavydovYetter.Bar.zeroEquiv k A B p

example :
    ((LinearMap.ker (d₁ F k)) ⧸ DavydovYetter.Bar.innerDerivations k F) ≃ₗ[k]
      (DavydovYetter.Bar.complex k p (𝟙_ _) (𝟙_ _)).homology 1 :=
  DavydovYetter.Bar.derivationQuotientEquiv k p
end

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] {C D : Type*}
    [Category* C] [Category* D] [MultifusionCategory k C] [MultitensorCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] (A B : RelativeCenter F) (n : ℕ) :
    IsZero ((DavydovYetter.Bar.complex k (DavydovYetter.Bar.centralizer k F) A B).homology (n+1)) :=
  DavydovYetter.Bar.ocneanu k F A B (Nat.succ_pos _)

#print axioms DavydovYetter.Bar.degreeZero_d
#print axioms DavydovYetter.Bar.zeroEquiv
#print axioms DavydovYetter.Bar.zeroEquiv_apply
#print axioms DavydovYetter.Bar.naturalOne_closed_iff
#print axioms DavydovYetter.Bar.inner_d
#print axioms DavydovYetter.Bar.mem_innerDerivations
#print axioms DavydovYetter.Bar.derivationClass_ker
#print axioms DavydovYetter.Bar.derivationQuotientEquiv
#print axioms DavydovYetter.Bar.derivationQuotientEquiv_mk
#print axioms DavydovYetter.Bar.ofCoends
#print axioms HopfDouble.Relative.centralIso
#print axioms HopfDouble.Relative.centralIso_over
#print axioms HopfDouble.Relative.centralIso_inverse_over
#print axioms HopfDouble.Relative.centralIso_strict
#print axioms HopfDouble.Relative.centralIso_inverse_strict
#print axioms HopfDouble.Relative.centralIso_action
#print axioms HopfDouble.Relative.centralIso_crossing
#print axioms DavydovYetter.Bar.read_zero
#print axioms DavydovYetter.Bar.read_head
#print axioms DavydovYetter.Bar.read_d
#print axioms DavydovYetter.Bar.d_apply
#print axioms DavydovYetter.Bar.complex_eq
#print axioms DavydovYetter.Bar.comparisonIso
#print axioms DavydovYetter.Bar.cohomologyEquiv
#print axioms DavydovYetter.Bar.module_action
#print axioms DavydovYetter.Bar.moduleComparisonIso
#print axioms DavydovYetter.Bar.naturalComparison
#print axioms DavydovYetter.Bar.cohomologyFunctor
#print axioms DavydovYetter.Bar.coefficient_maps
#print axioms DavydovYetter.Bar.iteratedCoendEquiv
#print axioms DavydovYetter.Bar.coend_differential
#print axioms DavydovYetter.Bar.multifusion_center
#print axioms DavydovYetter.Bar.multifusion_central_modules
#print axioms DavydovYetter.Bar.ocneanu
#print axioms DavydovYetter.Bar.exists_primitive
#print axioms DavydovYetter.Bar.multifusion_of_dimension_ne_zero
#print axioms DavydovYetter.Bar.ocneanu_of_dimension_ne_zero
#print axioms RelativeCenter.rightRigidCategory
#print axioms exists_primitive
#print axioms Multilinear.ocneanu
