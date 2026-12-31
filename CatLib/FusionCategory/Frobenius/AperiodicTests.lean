/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:53:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PeriodicFamilies
public import CatLib.FusionCategory.Frobenius.WeightedPentagon

/-! # Reduction of the universal tests to nonperiodic systems -/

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

open External

/-- An obstruction must have infinite image and admit no periodic
comparison at any coefficient place. -/
theorem PeriodicComparison.infinite (a : WeightedOrdered r n) [FiniteDimensional ℂ V]
    (h : ¬ PeriodicComparison τ) : (Set.range τ).Infinite := by
  intro m
  obtain ⟨κ⟩ := padic_iso 2
  obtain ⟨π,c,e,_,j⟩ := finite_prepared κ τ m
  exact h (Transportable.periodic (κ := κ) a ⟨π,c,e,j⟩)

theorem exceptional_fans_iff (a : WeightedOrdered r n) (hr : 0 < r) :
    ExceptionalFans n r ↔ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ (Ordered r n) V), τ.IsIrreducible →
        ¬ PeriodicComparison τ → FanDetection τ := by
  rw [exceptional_iff a hr]
  refine ⟨fun h V _ _ _ τ i j => h _ τ i (PeriodicComparison.infinite a j)
    (fun _ _ _ k => j (k.periodic a)),?_⟩
  intro h V _ _ _ τ i _ _
  by_cases y : PeriodicComparison τ
  · apply y.fan hr
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    have : IsSimpleModule (MonoidAlgebra ℂ (Ordered r n)) τ.asModule := inferInstance
    infer_instance
  exact h V τ i y

/-- Each remaining linear problem only involves one five-point and
one four-point representation, with no shared choices to supply. -/
theorem aperiodic_pentagon_iff (hr : 0 < r) :
    PentagonTests r ↔
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (τ : Representation ℂ (Ordered r 5) V), τ.IsSemisimpleRepresentation →
          ¬ PeriodicComparison τ → EdgeSemisimple τ Five.chart) ∧
      (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
        (d : Sample r V), ¬ PeriodicComparison d.ρ → d.InSpan) := by
  rw [Weighted.pentagon_iff hr]
  refine ⟨fun h => ⟨fun _ _ _ _ τ s _ => h.1 _ τ s,fun _ _ _ _ d _ => h.2 _ d⟩,?_⟩
  intro h
  constructor
  · intro V _ _ _ τ s
    by_cases y : PeriodicComparison τ
    · exact (y.five hr s).1
    exact h.1 V τ s y
  intro V _ _ _ d
  by_cases y : PeriodicComparison d.ρ
  · obtain ⟨μ,u⟩ := (y.five hr d.ss).2
    exact d.inSpan_of_solves (u d rfl)
  exact h.2 V d y

end Association

end CatLib.Frobenius.Growth
