/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:05:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointRestriction

/-! # First cohomology on all active sets for rigid summands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open ArtinBraid Disk Disk.Intervals Sphere BraidPadding Disk.Cuts
variable {n m a b i j k r : ℕ}

open External Boundary groupCohomology

variable {A : Finset ℕ}

theorem simple_rigid_boundary (a : WeightedOrdered r A.card) (hr : 0 < r)
    (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (irr : B.ρ.IsIrreducible) (h : AdjointRigid B.ρ) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B := by
  apply joint_of_active_fans ok size B irr
  intro τ d
  have i : τ.IsIrreducible := irreducible_of_pull (Delete.active r ok)
    (show Representation.IsIrreducible (τ.comp (Delete.active r ok)) by rw [d]; exact irr)
  have s : τ.IsSemisimpleRepresentation := by
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    have : IsSimpleModule (MonoidAlgebra ℂ (Ordered r A.card)) τ.asModule := inferInstance
    infer_instance
  have t : AdjointRigid τ := AdjointRigid.of_pull (Delete.active_onto r ok) (by rw [d]; exact h)
  exact (t.summands s).fan s a hr

/-- On the active subgroup it suffices to test the endomorphism systems
of its simple constituents for cohomological rigidity. -/
theorem rigid_boundary (a : WeightedOrdered r A.card) (hr : 0 < r)
    (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (s : B.ρ.IsSemisimpleRepresentation) (h : RigidSummands B.ρ) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B :=
  joint_of_simple_subrepresentations _ B s fun C _ irr i e w =>
    simple_rigid_boundary a hr ok size C irr (h.of_embedding irr i e w)

/-- A failure of detection with simple coefficients forces two
nonzero classes, one with the given coefficients and one in the
endomorphism system. -/
theorem adjoint_of_failure (a : WeightedOrdered r A.card) (hr : 0 < r)
    (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (irr : B.ρ.IsIrreducible)
    (h : ¬ JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B) :
    (Set.range B.ρ).Infinite ∧
      ∃ b : cocycles₁ (Rep.of (B.ρ.linHom B.ρ)), H1π _ b ≠ 0 := by
  refine ⟨fun t => h (finite_boundary a hr ok size B t),?_⟩
  by_contra! m
  exact h (simple_rigid_boundary a hr ok size B irr (fun b _ => m b))

end Association

end CatLib.Frobenius.Growth
