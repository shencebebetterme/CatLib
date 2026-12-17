/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:08:21 +08:00
-/
import CatLib.FusionCategory.Finiteness.AssociatorLocus

/-! # Orbits in a scheme that may also contain nonfusion points -/

open CategoryTheory CatLib CatLib.Affine CatLib.FusionMultiplicity CatLib.FusionMultiplicity.Rules

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

example (A : N.Recoupling k) [RigidCategory A.Space] :
    A.InfinitesimallyRigid := A.infinitesimallyRigid_of_rigid

example {A B : N.Recoupling k} (hA : A ∈ N.fusionLocus k)
    (hB : B ∈ MulAction.orbit (N.VertexGauge k) A) :
    B ∈ N.fusionLocus k := N.mem_fusionLocus_of_mem_orbit k hA hB

example : Finite (Quotient (N.fusionGaugeRel k)) := N.finite_fusion_orbits k

example (A : N.fusionLocus k) :
    @IsOpen _ (TopologicalSpace.induced Subtype.val (pointTopology (recouplingChart N k).point))
      {B : N.fusionLocus k | B.val ∈ MulAction.orbit (N.VertexGauge k) A.val} :=
  N.isOpen_fusion_orbit k A

example (A : N.fusionLocus k) :
    @IsClosed _ (N.fusionLocusTopology k)
      {B : N.fusionLocus k | B.val ∈ MulAction.orbit (N.VertexGauge k) A.val} :=
  N.isClosed_fusion_orbit k A

#print axioms OrbitChart.isOpen_class_on
#print axioms Recoupling.infinitesimallyRigid_of_rigid
#print axioms mem_fusionLocus_of_mem_orbit
#print axioms finite_fusion_orbits
#print axioms finite_fusion_recoupling_categories
#print axioms isClosed_fusion_orbit
#print axioms isOpen_fusion_orbit
