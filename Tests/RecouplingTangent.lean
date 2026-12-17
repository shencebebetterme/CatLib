/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:03:34 +08:00
-/
import CatLib.FusionCategory.Deformation.RecouplingTangent

/-! # Applying the categorical tangent criterion to matrix recouplings -/

noncomputable section
open CategoryTheory CatLib CatLib.Affine CatLib.DavydovYetter
open CatLib.FusionMultiplicity CatLib.FusionMultiplicity.Rules

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} (A : N.Recoupling k)

example (D : N.Recoupling (DualNumber k)) (h : D.map (residueDual k).toRingHom = A) :
    AssociatorDeformation A.Space := A.firstOrderAssociator D h

example (D : N.Recoupling (DualNumber k)) (h : D.map (residueDual k).toRingHom = A) :
    d₃ A.Space k (A.tangentCochain D) = 0 := A.tangentCochain_closed D h

example [Subsingleton (H3 A.Space k)] (D : N.Recoupling (DualNumber k))
    (h : D.map (residueDual k).toRingHom = A) :
    ∃ g : N.VertexGauge (DualNumber k), mapGauge (residueDual k).toRingHom g = 1 ∧
      g • A.map (algebraMap k (DualNumber k)) = D :=
  A.infinitesimallyRigid_of_subsingleton_H3 D h

example [Subsingleton (H3 A.Space k)] :
    TangentSurjective A.orbitMap (N.gaugeIdentity k) := A.tangentSurjective_of_subsingleton_H3

example [Subsingleton (H3 A.Space k)] {R : Type} [CommRing R] [Algebra k R]
    (x : R →ₐ[k] k) [IsAdicComplete (RingHom.ker x) R] : A.RigidOver x :=
  A.formal_rigidity A.infinitesimallyRigid_of_subsingleton_H3 x

#print axioms Recoupling.tangentCochain_closed
#print axioms Recoupling.firstOrderAssociator
#print axioms Recoupling.comparison_pure
#print axioms Recoupling.exists_normalized_primitive
#print axioms Recoupling.tangentGauge_smul
#print axioms Recoupling.infinitesimallyRigid_of_subsingleton_H3
#print axioms Recoupling.tangentSurjective_of_subsingleton_H3
