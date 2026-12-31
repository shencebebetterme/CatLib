/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:42:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FanVariations

/-! # A discreteness criterion for first cohomology on the boundary -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association

open Sphere Hodge Hodge.Weighted groupCohomology
variable {n r ℓ p k : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
    {D : Pencil.Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}

open External Boundary Constituent

/-- A putative failure with the same matrix algebra and the same
individual conjugacy classes on the interval twists. -/
def SameData (τ π : Representation ℂ (Ordered r n) V) : Prop :=
  ¬ FanDetection π ∧ π.IsSemisimpleRepresentation ∧ (τ.IsIrreducible → π.IsIrreducible) ∧
  Submodule.span ℂ (Set.range π) = Submodule.span ℂ (Set.range τ) ∧
  ∀ u v, u ≤ v → v ≤ n → ∃ L : End ℂ V, IsUnit L ∧
    L * π (meridian r n u v) = τ (meridian r n u v) * L

variable [FiniteDimensional ℂ V]

/-- If a single fan test fails then one word has infinitely many
different traces among failures with the same local monodromy data. -/
theorem infinite_fan_traces (a : WeightedOrdered r n) (hr : 0 < r)
    (s : τ.IsSemisimpleRepresentation) (bad : ¬ FanDetection τ) :
    ∃ g : Ordered r n, {x : ℂ | ∃ π, SameData τ π ∧ character π g = x}.Infinite := by
  have := ordered_fg r n
  obtain ⟨ℓ,w,κ,h⟩ := common_bounded (fun _ : Unit => τ)
  obtain ⟨ρ,c,e⟩ := extend_bounded κ τ (h ())
  rw [← e] at s bad ⊢
  obtain ⟨σ,g,_,inf,k⟩ := fan_variations a hr c (1 : GroupOf r n →ₜ* Unit) s bad
  exact ⟨g,inf.mono (by rintro _ ⟨i,rfl⟩; exact ⟨_,k i,rfl⟩)⟩

theorem fan_of_finite_traces (a : WeightedOrdered r n) (hr : 0 < r)
    (s : τ.IsSemisimpleRepresentation)
    (h : ∀ g, {x : ℂ | ∃ π, SameData τ π ∧ character π g = x}.Finite) :
    FanDetection τ := by
  by_contra bad
  obtain ⟨g,b⟩ := infinite_fan_traces a hr s bad
  exact b (h g)

end Association

end CatLib.Frobenius.Growth
