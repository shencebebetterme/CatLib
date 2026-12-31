/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:59:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SimultaneousReturns

/-! # Uniform pentagon and fan detection for rigid summands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere External groupCohomology Constituent
open External.Companion (incl)

variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {G : Type} [Group G]
    {π : Representation ℂ G V} {R : Representation ℂ (completion G) V}
    {α : completion G →ₜ* completion G}

open Hodge Hodge.Weighted
variable {τ : Representation ℂ (Ordered r n) V} [FiniteDimensional ℂ V]

theorem RigidSummands.periodic (h : RigidSummands τ) (s : τ.IsSemisimpleRepresentation)
    (a : WeightedOrdered r n) : PeriodicComparison τ := by
  have := ordered_fg r n
  obtain ⟨ℓ,v,κ,j⟩ := common_bounded (fun _ : Unit => τ)
  obtain ⟨p,D,f,σ,t,q,ne,u⟩ := simultaneous_returns (A := fun _ : Unit => τ) (κ := κ) a
    fun i => .inr ⟨j i,s,h⟩
  exact ⟨ℓ,v,κ,p,D,f,σ,t,q,ne,u ()⟩

theorem RigidSummands.fan (h : RigidSummands τ) (s : τ.IsSemisimpleRepresentation)
    (a : WeightedOrdered r n) (hr : 0 < r) : FanDetection τ :=
  (h.periodic s a).fan hr s

/-- No coefficient place, local semisimplicity or Frobenius action
is required as part of the input on a representation. -/
theorem rigid_pentagon (a : WeightedOrdered r 5) (hr : 0 < r)
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    ∃ S : FourForms V r, ∀ π : Representation ℂ (Ordered r 5) V,
      (Set.range π).Finite ∨ (π.IsSemisimpleRepresentation ∧ RigidSummands π) →
      ∃ h : EdgeSemisimple π Five.chart, SimpleTests S π Five.chart h := by
  let P (π : Representation ℂ (Ordered r 5) V) :=
    (Set.range π).Finite ∨ (π.IsSemisimpleRepresentation ∧ RigidSummands π)
  obtain ⟨S,u⟩ := pentagon_on P hr (fun _ t => periodic_family a t)
  refine ⟨S,fun π h => u π ?_ h⟩
  exact h.elim (RepresentationTheory.semisimple_of_finite_image π) And.left

/-- In the irreducible boundary test a counterexample requires a
nontrivial adjoint deformation as well as failure of periodicity. -/
theorem AdjointRigid.deforms_of_aperiodic (a : WeightedOrdered r n)
    (s : τ.IsSemisimpleRepresentation) (h : ¬ PeriodicComparison τ) :
    ∃ b : cocycles₁ (Rep.of (τ.linHom τ)), H1π _ b ≠ 0 := by
  by_contra! m
  have u : AdjointRigid τ := fun b _ => m b
  exact h ((u.summands s).periodic s a)

end Association

end CatLib.Frobenius.Growth
