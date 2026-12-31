/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:00:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SpecializedPentagon

/-! # The universal pentagon test over number fields -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

open Sphere Hodge Hodge.Weighted External groupCohomology
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

open Growth.Association

theorem edge_ss {n : ℕ} (ρ : Representation ℂ (Ordered r n) V) (p : Packets n) :
    ∀ᶠ s in atTop, EdgeSemisimple (action s ρ) p ↔ EdgeSemisimple ρ p := by
  have := ordered_fg r n
  filter_upwards [eventually_all.mpr fun e : Side => restriction_ss ρ (p.edge r e.property)]
    with s k
  constructor
  · intro t a b c h
    exact (k ⟨(a,b,c),h⟩).mp (t h)
  intro t a b c h
  exact (k ⟨(a,b,c),h⟩).mpr (t h)

theorem edges_iff :
    Edges r ↔ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ (Ordered r 5) V), τ.IsSemisimpleRepresentation →
        NumberAction τ → EdgeSemisimple τ Five.chart := by
  refine ⟨fun h V _ _ _ τ t _ => h V τ t,?_⟩
  intro h V _ _ _ τ t
  have := ordered_fg r 5
  obtain ⟨s,e,n,k⟩ := ((action_ss τ).and ((number_action τ).and (edge_ss τ Five.chart))).exists
  intro a b c u
  exact k.mp (h V _ (e.mpr t) n) u

theorem samples_iff :
    Weighted.Tests r ↔ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (d : Sample r V), NumberSample d → d.InSpan := by
  refine ⟨fun h V _ _ _ d _ => h V d,?_⟩
  intro h V _ _ _ d
  obtain ⟨s,t,k⟩ := ((Problem.numbers d).and (Problem.in_span_iff d)).exists
  exact k.mp (h V _ t)

/-- Both parts concern only arithmetic coefficients and only five-point
actions with no periodic comparison. The auxiliary four-point action
in the second part is allowed to be periodic. -/
def NumberPentagon (r : ℕ) : Prop :=
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (Ordered r 5) V), τ.IsSemisimpleRepresentation →
      NumberAction τ → ¬ PeriodicComparison τ → EdgeSemisimple τ Five.chart) ∧
  (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : Sample r V), NumberSample d → ¬ PeriodicComparison d.ρ → d.InSpan)

/-- Neither direction assumes a density theorem for arithmetic orbits. -/
theorem number_pentagon_iff (hr : 0 < r) : PentagonTests r ↔ NumberPentagon r := by
  rw [Weighted.pentagon_iff hr,edges_iff,samples_iff]
  refine ⟨fun h => ⟨fun _ _ _ _ τ s n _ => h.1 _ τ s n,fun _ _ _ _ d n _ => h.2 _ d n⟩,?_⟩
  intro h
  constructor
  · intro V _ _ _ τ s n
    by_cases p : PeriodicComparison τ
    · exact (p.five hr s).1
    exact h.1 V τ s n p
  intro V _ _ _ d n
  by_cases p : PeriodicComparison d.ρ
  · obtain ⟨_,u⟩ := (p.five hr d.ss).2
    exact d.inSpan_of_solves (u d rfl)
  exact h.2 V d n p

end CatLib.Frobenius.AlgebraicPoints
