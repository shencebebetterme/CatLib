/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:26:58 +08:00
-/
module

public import CatLib.Classification.RankFive.StrictWeak
public import CatLib.Classification.RankFive.Involution.Recognition
public import CatLib.Classification.RankFive.Involution.Field
public import CatLib.FusionCategory.Indicators.PerronQuadratic

/-!
# Rank five with two invertible objects

Nonintegrality forces a moving pair. In the strictly weakly integral
case the two possible tables are identified by duality. Outside weak
integrality the dimension field is quadratic, and the joint estimate
on the two rotation traces distinguishes the two remaining rules.

See S. Palcoux, *Grothendieck rings of complex fusion categories:
rank 5*, hexagon:2611.00986v3, §§9.1–10, pp. 17–20.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory FusionTable IntrinsicSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

namespace InvolutionOrbit

/-- A moving pair and a nonrational global dimension leave two rules. -/
theorem irrational_rule (o : InvolutionOrbit C) (pu : IsPseudoUnitary C)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level8) ∨
    Relabels (categoryRule ℂ C) (table .izumiEquivariantization) := by
  obtain ⟨q⟩ := o.exists_orbit pu irr
  obtain ⟨p,hs,hp⟩ := pu.existsUnique_positivePivot.exists
  obtain ⟨c,low,δ,odd,even,five⟩ :=
    perron_quadratic p hs hp (q.degree irr) q.conjugation q.conjugation_ne
  have joint : RotationBounds q.delta (q.gamma (o.movingSign p) (o.fixedSign p)) := by
    rw [← q.delta_field,← q.gamma_field p hs hp]
    exact RotationBounds.of_conductor c low δ odd even five
  exact (q.trace_bounds p hs hp joint).classification pu

end InvolutionOrbit

/-- The non-weakly-integral branch for an order-two group of invertibles.
No braiding or given pivotal structure is needed. -/
theorem involution_irrational_rule (rank : Fintype.card (SimpleClass C) = 5)
    (pu : IsPseudoUnitary C) (unitOrder : Nat.card (Skeleton C)ˣ = 2)
    (irr : ¬ IsWeaklyIntegralFusion (C := C) ℂ) :
    Relabels (categoryRule ℂ C) (table .adjointSU2Level8) ∨
    Relabels (categoryRule ℂ C) (table .izumiEquivariantization) := by
  obtain ⟨o⟩ := involution_orbit_of_two rank pu unitOrder (fun hi => irr (hi.isWeaklyIntegral ℂ))
  exact o.irrational_rule pu irr

end CatLib.RankFive
