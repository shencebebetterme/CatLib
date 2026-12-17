/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 01:10:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeletionDescent

/-! # Rigid integrality in rank three on four strands -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals RankOneUpdate
  Constituent OrderedCover Hexagon FourStrands
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
variable {I : Type*} {w : Fin 4 → I}


variable [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

/-- An arbitrary coloring is allowed. No assumption on the image of the
determinant is needed. -/
theorem integralModel_four_rank_three (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))
    (dim : finrank ℂ V = 3) : IntegralModel ρ := by
  by_cases simple : (ordered ρ).IsIrreducible
  case neg => exact integralModel_of_reducible ρ irr q simple (.inl (by omega))
  by_cases small : IntervalReflections ρ
  · exact integralModel_rank_three_reflections ρ irr q small dim.le
  have sc : ProperScalar ρ := by
    by_contra ns
    exact small (reflections ρ simple q dim ns)
  let := Module.nontrivial_of_finrank_pos (show 0 < finrank ℂ V by omega)
  obtain ⟨j,f,z,h⟩ := Forget.factor ρ simple q dim sc
  obtain ⟨r⟩ := Forget.retract (Forget.fixed ρ simple q small z h)
  have ker := Forget.kernel_scalar ρ simple q dim h r
  apply Forget.ascend r ρ ker irr q _ (by omega)
  apply integralModel_three_quasi _ (Forget.descend_simple r ρ ker irr) _
    (Forget.descend_rigid r ρ ker rig)
  intro g hg
  obtain ⟨m,hm,t⟩ := q _ (r.lift_disk g hg)
  refine ⟨m,hm,?_⟩
  change IsNilpotent (ρ (r.s (g^m)) - 1)
  rw [map_pow]
  exact t

end CatLib.Frobenius.External
