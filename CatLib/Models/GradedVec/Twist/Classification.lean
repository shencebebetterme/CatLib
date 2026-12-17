/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 10:49:46 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.GradingGroup
public import CatLib.Models.GradedVec.Twist.LabeledClassification
public import CatLib.Models.GradedVec.Twist.Reindex

/-! # Tensor equivalences of pointed graded models

The categories Vec_G^ω and Vec_H^η are k-linearly tensor equivalent exactly when
a group isomorphism f : G ≃* H identifies [ω] with [f*η] in H³(G,kˣ).
This statement applies over any field, also for infinite grading groups.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedGradedVec
open CategoryTheory GradedVec
universe u
variable {k G H : Type u} [Field k] [Group G] [Group H]
  {ω : G → G → G → kˣ} {η : H → H → H → kˣ}
  (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η)

theorem gradingGroupEquiv_val (a : G) : (gradingGroupEquiv ω hω a : Skeleton (TwistedGradedVec ω hω)) =
    toSkeleton (C := TwistedGradedVec ω hω) (line k a) :=
  toSkeleton_eq_toSkeleton_iff.mpr ⟨SimpleClass.repOfIso (line k a)⟩

/-- An equivalence carrying degree a to f(a) carries k_a to an object isomorphic to k_{f(a)}. -/
theorem maps_line_to_gradingGroupOfEquivalence
    (E : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη) [E.functor.Monoidal] (a : G) :
    Nonempty (E.functor.obj (line k a) ≅ line k (gradingGroupOfEquivalence ω hω hη E a)) := by
  let f := gradingGroupOfEquivalence ω hω hη E
  have eq : gradingGroupEquiv η hη (f a) = Units.mapEquiv (Skeleton.mulEquiv E) (gradingGroupEquiv ω hω a) :=
    (gradingGroupEquiv η hη).apply_symm_apply _
  have h := congrArg Units.val eq
  change (gradingGroupEquiv η hη (f a) : Skeleton (TwistedGradedVec η hη)) =
    Skeleton.mulEquiv E (gradingGroupEquiv ω hω a : Skeleton (TwistedGradedVec ω hω)) at h
  rw [gradingGroupEquiv_val, gradingGroupEquiv_val] at h
  apply toSkeleton_eq_toSkeleton_iff.mp
  refine Eq.trans ?_ h.symm
  exact toSkeleton_eq_toSkeleton_iff.mpr ⟨E.functor.mapIso (fromSkeletonToSkeletonIso _).symm⟩

/-- Classification of the models up to arbitrary k-linear tensor equivalence, allowing the grading
group to vary. The pullback f*η is represented by (a,b,c) ↦ η(fa,fb,fc). -/
theorem equivalent_iff_groupIso_cohomologyClass :
    (∃ e : TwistedGradedVec ω hω ≌ TwistedGradedVec η hη, e.functor.Linear k ∧ Nonempty e.functor.Monoidal) ↔
      ∃ f : G ≃* H, hω.cohomologyClass = (hη.comap f.toMonoidHom).cohomologyClass := by
  constructor
  · rintro ⟨E, lin, ⟨m⟩⟩
    let f := gradingGroupOfEquivalence ω hω hη E
    let R := regrade f hη
    have := regradeMonoidal f hη
    refine ⟨f, (equivalent_preserving_lines_iff hω (hη.comap f.toMonoidHom)).mp
      ⟨E.trans R, inferInstanceAs ((E.functor ⋙ R.functor).Linear k), ⟨inferInstance⟩, fun a => ?_⟩⟩
    obtain ⟨q⟩ := maps_line_to_gradingGroupOfEquivalence hω hη E a
    exact ⟨R.functor.mapIso q ≪≫ regradeLine f hη a⟩
  · rintro ⟨f, h⟩
    obtain ⟨E, ⟨m⟩, lin⟩ := equivalent_of_cohomologyClass_eq hω (hη.comap f.toMonoidHom) h
    let R := regrade f hη
    let := R.inverseMonoidal
    exact ⟨E.trans R.symm, inferInstanceAs ((E.functor ⋙ R.inverse).Linear k), ⟨inferInstance⟩⟩

end CatLib.TwistedGradedVec
