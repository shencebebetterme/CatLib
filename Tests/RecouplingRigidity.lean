/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:45:26 +08:00
-/
import CatLib.FusionCategory.Deformation.RecouplingRigidity

/-! From dual-number deformations to actual equivalences and formal rigidity. -/

open CategoryTheory CatLib.FusionMultiplicity

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
  (N : Rules I M) [Field k]

example (A : N.Recoupling k) (h : A.InfinitesimallyRigid)
    {R : Type} [CommRing R] [Algebra k R] (x : R →ₐ[k] k)
    [IsAdicComplete (RingHom.ker x) R] (D : N.Recoupling R) (hx : D.map x.toRingHom = A) :
    ∃ g : N.VertexGauge R, Rules.mapGauge x.toRingHom g = 1 ∧ g • A.map (algebraMap k R) = D :=
  A.formal_rigidity h x D hx

example [IsAlgClosed k] :
    ∃ T : Finset (N.Recoupling k), ∀ D : N.Recoupling k, D.InfinitesimallyRigid →
      ∃ A ∈ T, ∃ E : A.Space ≌ D.Space, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨T, _, h⟩ := N.finite_rigid_recoupling_categories k
  exact ⟨T, h⟩

#print axioms Rules.Recoupling.rigidOver_iff
#print axioms Rules.Recoupling.infinitesimallyRigid_iff
#print axioms Rules.Recoupling.formal_rigidity
#print axioms Rules.finite_rigid_recouplings
#print axioms Rules.finite_recoupling_orbits
#print axioms Rules.isOpen_recoupling_orbit
#print axioms Rules.finite_rigid_recoupling_categories
