/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 03:06:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActiveReduction
public import CatLib.FusionCategory.Frobenius.OutsideMark
public import CatLib.FusionCategory.Frobenius.RigidFour

/-! # Rigid integrality in rank three for every configuration

Apply the general active-configuration reduction with rank cutoff three.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open Module ArtinBraid BraidPadding Sphere ColoredBraid Disk Disk.Intervals Disk.Mask
  RankOneUpdate OrderedCover
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {I : Type*} {n k : ℕ} {w : Fin n → I} {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)

/-- Rigid integrality in rank three for any strand count and coloring.
The disk twists may be quasi-unipotent. No determinant hypothesis is needed. -/
theorem integralModel_rank_three (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))
    (dim : finrank ℂ V = 3) : IntegralModel ρ := by
  apply Profile.integralModel_of_active (P := False) _ (Profile.support_le ρ) dim.le irr q (fun h => h.elim) rig
  intro m hm _ u W _ _ _ σ lo hi active simple _ quasi _ rigid inf
  by_cases b : m = 4
  · subst m
    exact integralModel_four_rank_three σ simple quasi rigid (by omega)
  obtain ⟨r,rfl⟩ : ∃ r, m = r+1 := ⟨m-1,by omega⟩
  exact integralModel_active_strands σ simple quasi (by omega) (by omega) inf active

theorem integralModel_through_three (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))
    (dim : finrank ℂ V ≤ 3) : IntegralModel ρ := by
  rcases dim.eq_or_lt with e|e
  · exact integralModel_rank_three ρ irr q rig e
  exact integralModel_rank_three_reflections ρ irr q
    (intervalReflections_of_small ρ (by omega) q) dim

/-- The cyclic peripheral data satisfy the rigid-integrality conclusion
in ranks at most three on every configuration. -/
theorem rigidIntegrality_through_three (dim : finrank ℂ V ≤ 3) (irr : ρ.IsIrreducible)
    (localQuasi : ∀ L ∈ (twistData w).neighborhoods, ∀ g ∈ L, QuasiUnipotent ρ g)
    (van : (twistData w).middle (Rep.of (traceZero ρ).toRepresentation) = ⊥) :
    IntegralModel ρ := by
  apply integralModel_through_three ρ irr _ _ dim
  · intro g hg
    obtain ⟨L,hL,m⟩ := (cyclicTwists_peripheral w).transverse g hg
    exact localQuasi L hL g m
  exact (parabolic_iff_traceZero ρ).mpr ((twistData_iff w _).mp van)

end CatLib.Frobenius.External
