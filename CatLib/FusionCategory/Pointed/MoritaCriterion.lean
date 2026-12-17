/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:20:32 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.DualGroup
public import CatLib.FusionCategory.Pointed.GroupTheoreticalPresentation
public import CatLib.FusionCategory.Center.MoritaCriterion
public import CatLib.Models.GradedVec.Twist.Classification
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence

/-! # Categorical Morita equivalence of pointed categories -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory MonoidalCategory Limits SubgroupDatum
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u
variable {k G J : Type u} [Field k] [Group G] [Group J] [Finite G] [Finite J]
    [IsAlgClosed k] [CharZero k] {ω : G → G → G → kˣ} {η : J → J → J → kˣ}
    (h : IsAssociatorCocycle ω) (t : IsAssociatorCocycle η)
local notation "V" => TwistedGradedVec ω h
local notation "W" => TwistedGradedVec η t

/-- Naidu 5.8 in intrinsic coordinates. Test the group law of the
character extension, then the cohomology class of the triple products. -/
theorem morita_iff_dual_group :
    AreCategoricallyMoritaEquivalent.{u+1,u} k (V) (W) ↔
      ∃ (P : SubgroupDatum h) (s : P.Admissible) (a : J ≃* s.dualGroup),
        t.cohomologyClass = (s.dualAssociator_cocycle.comap a.toMonoidHom).cohomologyClass := by
  constructor
  · intro mor
    obtain ⟨H,ψ,hψ,E,lin,⟨mon⟩⟩ := exists_subgroupPresentation_of_morita ω h mor
    let P : SubgroupDatum h := ⟨H,ψ,hψ⟩
    have pt : IsPointedTensorCategory (C := GroupTheoreticalCategory h H ψ hψ) := by
      intro X _
      exact ((pointed η t _ (simple_obj E.inverse X)).map E.functor).of_iso (E.counitIso.app X)
    let s := P.pointed_dual_iff.mp pt
    obtain ⟨F,fl,⟨fm⟩,_⟩ := s.dual_equivalence
    let := F.inverseMonoidal
    exact ⟨P,s,(equivalent_iff_groupIso_cohomologyClass t s.dualAssociator_cocycle).mp
      ⟨E.trans F.symm,inferInstanceAs ((E.functor ⋙ F.inverse).Linear k),⟨inferInstance⟩⟩⟩
  rintro ⟨P,s,a,ha⟩
  obtain ⟨E,lin,⟨mon⟩⟩ := (equivalent_iff_groupIso_cohomologyClass t
    s.dualAssociator_cocycle).mpr ⟨a,ha⟩
  obtain ⟨F,fl,⟨fm⟩,_⟩ := s.dual_equivalence
  let Z := (FusionCenter.braidedEquivalence (k := k) E).trans
    ((FusionCenter.braidedEquivalence (k := k) F).trans
      (GroupTheoreticalCategory.centerEquivalence h P.H P.ψ P.law))
  exact Z.moritaOfCenters

/-- The same criterion detects braided equivalence of twisted doubles. -/
theorem centers_iff_dual_group :
    HaveEquivalentCenters k (V) (W) ↔
      ∃ (P : SubgroupDatum h) (s : P.Admissible) (a : J ≃* s.dualGroup),
        t.cohomologyClass = (s.dualAssociator_cocycle.comap a.toMonoidHom).cohomologyClass :=
  (categoricallyMoritaEquivalent_iff_equivalentCenters).symm.trans (morita_iff_dual_group h t)

end CatLib.TwistedGradedVec
