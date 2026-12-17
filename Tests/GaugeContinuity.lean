/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:36:21 +08:00
-/
import CatLib.FusionCategory.Deformation.GaugeContinuity

/-! # Fixed changes of basis on the whole associator scheme -/

open CatLib CatLib.Affine CatLib.FusionMultiplicity CatLib.FusionMultiplicity.Rules

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    (k : Type) [Field k]

example (g : N.VertexGauge R) (A : N.Recoupling S) :
    (A.specialize R).comp (N.gaugeAutomorphism R g).toAlgHom =
      (mapGauge (algebraMap R S) g • A).specialize R :=
  N.specialize_comp_gaugePullback R g A

example (g : N.VertexGauge k) :
    @Continuous _ _ (pointTopology (recouplingChart N k).point)
      (pointTopology (recouplingChart N k).point) (fun A : N.Recoupling k => g • A) :=
  N.continuous_gauge k g

example (g : N.VertexGauge k) {U : Set (N.Recoupling k)}
    (h : @IsOpen _ (pointTopology (recouplingChart N k).point) U) :
    @IsOpen _ (pointTopology (recouplingChart N k).point) {A | g • A ∈ U} := by
  let := pointTopology (recouplingChart N k).point
  exact h.preimage (N.continuous_gauge k g)

#print axioms continuous_of_pullback
#print axioms associatorAlgebraEquiv_comp_gaugePullback
#print axioms specialize_comp_gaugePullback
#print axioms gaugeAutomorphism
#print axioms continuous_gauge
