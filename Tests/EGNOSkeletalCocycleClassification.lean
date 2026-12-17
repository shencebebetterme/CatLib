/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:56:17 +08:00
-/
import CatLib.CategoryTheory.Monoidal.SkeletalCocycleClassification

/-! EGNO 2.6.1, including the two nonemptiness conditions in the authors' corrections. -/

open CategoryTheory groupCohomology CatLib CatLib.SkeletalCocycle
noncomputable section
universe u
variable {G H A : Type u} [Group G] [Group H] [CommGroup A]
  {ω : G → G → G → A} {η : H → H → H → A}
  (hω : IsAssociatorCocycle ω) (hη : IsAssociatorCocycle η) (f : G →* H)

example (m n : (functor hω hη f).Monoidal) :
    structureClass hω hη f m = structureClass hω hη f n ↔
      Nonempty (MonoidalIso hω hη f m n) := structureClass_eq_iff hω hη f m n

example (m n : (functor hω hη f).Monoidal) [Nonempty (MonoidalIso hω hη f m n)] :
    AddTorsor (H1 (trivialAssociatorCoefficients G A)) (MonoidalIso hω hη f m n) :=
  monoidalIsoTorsor hω hη f m n

example (h : hω.cohomologyClass = (hη.comap f).cohomologyClass) :
    AddTorsor (H2 (trivialAssociatorCoefficients G A))
      (AssociatorGauge.Classes ω (fun a b c => η (f a) (f b) (f c))) :=
  structureClassTorsor hω hη f h

example {ν : G → G → G → A} (hν : IsAssociatorCocycle ν) :
    hω.outerOrbit = hν.outerOrbit ↔
      ∃ E : SkeletalCocycle ω hω ≌ SkeletalCocycle ν hν,
        FixesCoefficients E.functor ∧ Nonempty E.functor.Monoidal :=
  (equivalent_iff_outerOrbit hω hν).symm

#print axioms CatLib.SkeletalCocycle.monoidalIsoTorsor
#print axioms CatLib.SkeletalCocycle.monoidalIso_iff_ratio_zero
#print axioms CatLib.SkeletalCocycle.structureClass_eq_iff
#print axioms CatLib.SkeletalCocycle.structureClass_surjective
#print axioms CatLib.SkeletalCocycle.structureClassTorsor
#print axioms CatLib.SkeletalCocycle.class_eq_iff
#print axioms CatLib.SkeletalCocycle.classification
