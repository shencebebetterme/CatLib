/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 02:41:31 +08:00
-/
module

public import CatLib.GroupTheory.FiniteAssociators
public import CatLib.FusionCategory.Pointed.Classification
public import CatLib.Models.GradedVec.Twist.Cohomology
public import CatLib.Models.GradedVec.TwistedFusion

/-! # Finiteness of categorifications of a group ring

For the based ring `ℤ[G]`, a realization is a pointed fusion category with
a multiplicative identification of its invertible simple classes with `G`.
A finite list of actual categories `Vec_G^ξ` covers these realizations up to
linear tensor equivalence. See EGNO, *Tensor Categories*, §§2.6 and 4.10.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
open scoped Classical
universe u v
variable (k G : Type u) [Field k] [IsAlgClosed k] [Group G] [Finite G]
local notation "H" => groupCohomology (trivialAssociatorCoefficients G kˣ) 3

omit [Finite G] in
/-- A realization of the pointed rules with group `G` is linearly tensor
equivalent to `Vec_G^ξ` for a cohomology class on that same group. -/
theorem PointedFusionCategory.exists_ofClass {C : Type v} [Category.{u} C]
    [PointedFusionCategory k C] (label : G ≃* (Skeleton C)ˣ) :
    ∃ (ξ : H) (E : TwistedGradedVec.ofClass ξ ≌ C),
      E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨e,lin,⟨u₀⟩,⟨v₂⟩⟩ := gradedPresentationOn k (split_of_isAlgClosed C k) label
  obtain ⟨ω,h,E,linear,⟨mon⟩⟩ := reconstructOn k e u₀ v₂
  obtain ⟨F,⟨m⟩,l⟩ := TwistedGradedVec.equivalent_ofClass h h.cohomologyClass rfl
  let := F.inverseMonoidal
  exact ⟨h.cohomologyClass, F.symm.trans E,
    inferInstanceAs ((F.inverse ⋙ E.functor).Linear k), ⟨inferInstance⟩⟩

/-- A single finite list of pointed fusion categories suffices for all
categorifications of `ℤ[G]` in a fixed universe. Repetitions from
automorphisms of `G` are allowed. -/
theorem finite_pointed_categorifications :
    ∃ s : Finset H, ∀ (C : Type v) [Category.{u} C] [PointedFusionCategory k C],
      (G ≃* (Skeleton C)ˣ) → ∃ ξ ∈ s, ∃ E : TwistedGradedVec.ofClass ξ ≌ C,
        E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  let := finite_associator_cohomology G k
  let := Fintype.ofFinite H
  refine ⟨Finset.univ, ?_⟩
  intro C _ _ label
  obtain ⟨ξ,E,h⟩ := PointedFusionCategory.exists_ofClass k G label
  exact ⟨ξ,Finset.mem_univ _,E,h⟩

end CatLib
