/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:37:32 +08:00
-/
import CatLib.FusionCategory.Finiteness.OpenGauge

/-! # Ambient openness, without assumptions on the other pentagon solutions -/

open CategoryTheory CatLib CatLib.Affine CatLib.FusionMultiplicity CatLib.FusionMultiplicity.Rules

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type) [Field k] [IsAlgClosed k]

example (A : N.Recoupling k) (h : A.InfinitesimallyRigid) :
    @IsOpen _ (pointTopology (recouplingChart N k).point)
      (MulAction.orbit (N.VertexGauge k) A) :=
  N.isOpen_orbit_of_infinitesimallyRigid k A h

example [CharZero k] (A : N.Recoupling k) [RigidCategory A.Space] :
    @IsOpen _ (pointTopology (recouplingChart N k).point)
      (MulAction.orbit (N.VertexGauge k) A) :=
  N.isOpen_fusion_orbit_ambient k A ⟨inferInstance⟩

example [CharZero k] : @IsOpen _ (pointTopology (recouplingChart N k).point) (N.fusionLocus k) :=
  N.isOpen_fusionLocus k

#print axioms OrbitChart.interior_class_nonempty
#print axioms OrbitChart.isOpen_orbit
#print axioms isOpen_orbit_of_infinitesimallyRigid
#print axioms isOpen_fusion_orbit_ambient
#print axioms isOpen_fusionLocus
