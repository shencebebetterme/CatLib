/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:00:56 +08:00
-/
module

public import CatLib.FusionCategory.GoodReduction.Pointed
public import CatLib.GroupTheory.HenselianPowerRoots
public import CatLib.Models.GradedVec.Twist.Classification

/-! # Pointed lifting over Henselian local rings

For a group of order invertible in the residue field, any pointed
form lifts. We lift specified gauges as well. Even if equivalence of
the special fibers is allowed to permute the grading group, the field
fibers of the lifts remain tensor equivalent (EGNO 9.16.1).
-/

@[expose] public section
noncomputable section
namespace CatLib.PointedForm
open CategoryTheory IsLocalRing
universe u
variable {R G H k : Type u} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]
    [Group G] [Fintype G] [Group H] [Field k]
    (f : R →+* k) (surj : Function.Surjective f) (order : (Fintype.card G : k) ≠ 0)
include surj order

/-- The associator lifts exactly, before passage to equivalence classes. -/
theorem exists_lift (A : PointedForm k G) : ∃ B : PointedForm R G, B.map f = A := by
  obtain ⟨η,hη,eq⟩ := (liftsPowerRoots_of_henselian f surj order).lift_associator
    (surjective_residue_units f surj) A.pentagon
  refine ⟨⟨η,hη⟩,?_⟩
  have e : (fun a b c => Units.map f.toMonoidHom (η a b c)) = A.associator :=
    funext fun a => funext fun b => funext fun c => eq a b c
  cases A
  simp only [map,PointedForm.mk.injEq]
  exact e

/-- Every comparing two-cochain lifts, including the identity comparison. -/
theorem lift_gauge (A B : PointedForm R G) {j : G → G → kˣ}
    (h : IsAssociatorGauge (A.map f).associator (B.map f).associator j) :
    ∃ J, IsAssociatorGauge A.associator B.associator J ∧
      ∀ a b, Units.map f.toMonoidHom (J a b) = j a b :=
  (liftsPowerRoots_of_henselian f surj order).lift_gauge
    (surjective_residue_units f surj) A.pentagon B.pentagon h

/-- An equivalence on reduction induces a reindexing of degrees and
an integral gauge, with no prior labeling hypothesis on the equivalence. -/
theorem lift_equivalence (A : PointedForm R G) (B : PointedForm R H) (e : A.Fiber f ≌ B.Fiber f)
    [e.functor.Linear k] [e.functor.Monoidal] :
    ∃ g : G ≃* H, AssociatorCohomologous A.associator
      (fun a b c => B.associator (g a) (g b) (g c)) := by
  obtain ⟨g,hg⟩ := (TwistedGradedVec.equivalent_iff_groupIso_cohomologyClass
    (A.map f).pentagon (B.map f).pentagon).mp ⟨e,inferInstance,⟨inferInstance⟩⟩
  obtain ⟨j,hj⟩ := ((A.map f).pentagon.cohomologyClass_eq_iff
    ((B.map f).pentagon.comap g.toMonoidHom)).mp hg
  let D : PointedForm R G := ⟨_,B.pentagon.comap g.toMonoidHom⟩
  obtain ⟨J,hJ,_⟩ := lift_gauge f surj order A D (j := j) hj
  exact ⟨g,J,hJ⟩

/-- In particular, uniqueness holds after any scalar extension to a
field, including the fraction field of a complete local domain. -/
theorem equivalent_fibers (A : PointedForm R G) (B : PointedForm R H) (e : A.Fiber f ≌ B.Fiber f)
    [e.functor.Linear k] [e.functor.Monoidal] {K : Type u} [Field K] (ι : R →+* K) :
    ∃ t : A.Fiber ι ≌ B.Fiber ι, t.functor.Linear K ∧ Nonempty t.functor.Monoidal := by
  obtain ⟨g,j,h⟩ := lift_equivalence f surj order A B e
  apply (TwistedGradedVec.equivalent_iff_groupIso_cohomologyClass
    (A.map ι).pentagon (B.map ι).pentagon).mpr
  refine ⟨g,((A.map ι).pentagon.cohomologyClass_eq_iff
    ((B.map ι).pentagon.comap g.toMonoidHom)).mpr ⟨fun a b => Units.map ι.toMonoidHom (j a b),?_⟩⟩
  intro a b c
  exact congrArg (Units.map ι.toMonoidHom) (h a b c) |>.trans
    (by simp only [associatorCoboundary,map_mul,map_div]; rfl)

end CatLib.PointedForm
