/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:20:33 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Galois

/-! # Two traces separating the gauge orbits

In a cube of a single label, two intermediate labels give simultaneous
changes of basis on the left and the right. The unit gives the vacuum
coefficient and the cubed label gives the trace on the repeated channel.
For even E₆ these two traces distinguish both independent signs.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.Rules.Recoupling

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [CommRing k] {N : Rules I M}

/-- On a diagonal block of a cube, the two changes of basis agree if
the intermediate object is the unit or the cubed simple itself. -/
theorem trace_cube (R : N.Recoupling k) (u : N.VertexGauge k) (a d x : I)
    (h : x = a ∨ x = N.unit) :
    ((u • R).forward a a a d x x).trace = (R.forward a a a d x x).trace := by
  have t : N.rightGauge k a a a d x u = N.leftGauge k a a a d x u := by
    rcases h with rfl|rfl
    · rfl
    · simp [rightGauge,leftGauge]
  rw [smul_forward,gaugeForward,t]
  exact Matrix.trace_units_conj _ _

end CatLib.FusionMultiplicity.Rules.Recoupling

namespace CatLib.EvenE6
open Coordinates Matrix FusionMultiplicity
set_option backward.isDefEq.respectTransparency false

theorem vacuum_trace (R : Solution) :
    (R.forward 2 2 2 2 0 0).trace = (coordinates R).M 0 0 := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    Rules.Recoupling.forward,Matrix.of_apply,← eval_entry]
  change ((coordinates R).M 0 0 + 0) + (0+0) = _
  simp

theorem rotation_trace (R : Solution) :
    (R.forward 2 2 2 0 2 2).trace = (coordinates R).D.trace := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fin.sum_univ_two,
    Rules.Recoupling.forward,Matrix.of_apply,← eval_entry]
  change ((coordinates R).D 0 0 + 0) + ((coordinates R).D 1 1 + 0) = _
  simp

namespace Parameter

theorem rotation (a : Parameter) : (coordinates a.model.data).D.trace = (1+a.b*a.z)/2 := by
  rw [a.coordinates_eq,Matrix.trace_fin_two]
  change phaseValue _ _ + -(a.b * phaseValue _ _) = _
  unfold phaseValue
  linear_combination -(a.z+1)/4 * a.b_sq

/-- Equality of gauge orbits forces equality of both signs. -/
theorem eq_of_gauge {a c : Parameter} (u : Gauge) (h : u • c.model.data = a.model.data) :
    a = c := by
  have v := c.model.data.trace_cube u 2 2 0 (Or.inr rfl)
  rw [h,vacuum_trace,vacuum_trace,a.vacuum,c.vacuum] at v
  have e : a.z = c.z := by linear_combination 2 * v
  have t := c.model.data.trace_cube u 2 0 2 (Or.inl rfl)
  rw [h,rotation_trace,rotation_trace,a.rotation,c.rotation,e] at t
  refine Parameter.ext ?_ e
  apply mul_right_cancel₀ c.z_ne
  linear_combination 2 * t

end Parameter
end CatLib.EvenE6
