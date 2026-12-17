/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:56:45 +08:00
-/
import CatLib.FusionCategory.GoodReduction.FusionLift

open CatLib CategoryTheory IsLocalRing CatLib.FusionMultiplicity.Rules

variable {R k : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] [IsAlgClosed k] {C : Type*} [Category.{0} C] [FusionCategory k C]
    (f : R →+* k) (surj : Function.Surjective f)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hd : categoricalDimOfIso k s ≠ 0)
include surj hd

example {K : Type} [Field K] (g : R →+* K) :
    ∃ (P : RecouplingPresentation k C) (A : P.rules.RigidForm R),
      A.map f = P.form ∧ Nonempty (FusionCategory K (A.map g).Space) ∧
      (∃ e : (A.map f).Space ≌ C, e.functor.Linear k ∧ Nonempty e.functor.Monoidal) ∧
      ∀ B : P.rules.RigidForm R, B.map f = P.form →
        ∃ u : P.rules.VertexGauge R, mapGauge f u = 1 ∧ u • A.data = B.data := by
  obtain ⟨P,A,hA,e,h,hu⟩ := FusionCategory.exists_unique_lift f surj s hd
  exact ⟨P,A,hA,(h g).1,e,hu⟩

#print axioms Recoupling.left_unit_vacuum
#print axioms Recoupling.right_unit_vacuum
#print axioms Recoupling.vacuum_contraction
#print axioms RigidForm.rigid_of_reduction
#print axioms RigidForm.exists_unique_lift
#print axioms RecouplingPresentation.exists_unique_lift
#print axioms FusionCategory.exists_unique_lift
