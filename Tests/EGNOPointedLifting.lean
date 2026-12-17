/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:11:45 +08:00
-/
import CatLib.FusionCategory.GoodReduction.PointedLiftingTheorem

open CatLib CategoryTheory IsLocalRing

universe u
variable {R G k : Type u} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] [Group G] [Fintype G]
    (f : R →+* k) (surj : Function.Surjective f) (order : (Fintype.card G : k) ≠ 0)
include surj order

example (C : PointedForm k G) :
    ∃ D : PointedForm R G, D.map f = C ∧
      ∀ E : PointedForm R G, E.map f = C →
        ∃ e : D.Modules ≌ E.Modules, e.functor.Linear R ∧ Nonempty e.functor.Monoidal :=
  PointedForm.exists_unique_lift f surj order C

example (A B : PointedForm R G) (e : A.Fiber f ≌ B.Fiber f)
    [e.functor.Linear k] [e.functor.Monoidal] {K : Type u} [Field K] (ι : R →+* K) :
    ∃ t : A.Fiber ι ≌ B.Fiber ι, t.functor.Linear K ∧ Nonempty t.functor.Monoidal :=
  PointedForm.equivalent_fibers f surj order A B e ι

#print axioms LiftsPowerRoots.lift_associator
#print axioms LiftsPowerRoots.lift_gauge
#print axioms liftsPowerRoots_of_henselian
#print axioms PointedForm.exists_lift
#print axioms PointedForm.lift_gauge
#print axioms PointedForm.lift_equivalence
#print axioms PointedForm.equivalent_fibers
#print axioms PointedForm.gaugeMonoidal
#print axioms PointedForm.exists_unique_lift
#print axioms IsTensorInvertible.squaredNorm_eq_one
#print axioms categoricalDimOfIso_of_pointed
#print axioms PointedFusionCategory.exists_henselian_lift
