/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:36:49 +08:00
-/
module

public import CatLib.AlgebraicGeometry.OpenOrbit
public import CatLib.FusionCategory.Deformation.GaugeContinuity
public import CatLib.FusionCategory.Finiteness.AssociatorLocus

/-!
# Open orbits in the full variety of normalized associators

An infinitesimally rigid associator has a Zariski open gauge orbit in the
ambient pentagon variety. In characteristic zero this applies whenever
the graded category has duals. In particular the whole fusion locus is open.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory CatLib.Affine

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type) [Field k] [IsAlgClosed k]

/-- Even a single point with surjective orbit differential has an open
orbit. The other solutions of the pentagon need not have duals. -/
theorem isOpen_orbit_of_infinitesimallyRigid (A : N.Recoupling k) (h : A.InfinitesimallyRigid) :
    @IsOpen _ (pointTopology (recouplingChart N k).point)
      (MulAction.orbit (N.VertexGauge k) A) := by
  have := N.gaugeAlgebra_isDomain k
  exact (recouplingChart N k).isOpen_orbit (A.rigidAt h) (N.continuous_gauge k)

variable [CharZero k]

/-- Every fusion associator has an open gauge orbit in the entire variety. -/
theorem isOpen_fusion_orbit_ambient (A : N.Recoupling k) (h : A ∈ N.fusionLocus k) :
    @IsOpen _ (pointTopology (recouplingChart N k).point)
      (MulAction.orbit (N.VertexGauge k) A) := by
  obtain ⟨_⟩ := h
  exact N.isOpen_orbit_of_infinitesimallyRigid k A A.infinitesimallyRigid_of_rigid

/-- The points giving fusion categories form a Zariski open subset. -/
theorem isOpen_fusionLocus :
    @IsOpen _ (pointTopology (recouplingChart N k).point) (N.fusionLocus k) := by
  let := pointTopology (recouplingChart N k).point
  exact isOpen_iff_forall_mem_open.mpr fun A hA =>
    ⟨_, fun _ hB => N.mem_fusionLocus_of_mem_orbit k hA hB, N.isOpen_fusion_orbit_ambient k A hA,
      MulAction.mem_orbit_self A⟩

end CatLib.FusionMultiplicity.Rules
