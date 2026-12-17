/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:12:23 +08:00
-/
import CatLib.Modular.WZW.HighestQuotient

open CatLib CatLib.WZW CategoryTheory

variable (t : DynkinType) (k : ℕ) (a : Weight t k)

example (X : FiniteModuleRep ℂ (t.restricted k)) (x : X.V) (h : a.IsHighest X x) :
    ∃! f : a.highestQuotient ⟶ X.asModuleRep,
      (ModuleRep.linear f).hom a.highestVector = x :=
  a.existsUnique_highestLift h

example : (Weight.vacuum .G₂ 1).highestVector ≠ 0 :=
  Weight.highestVector_vacuum_ne_zero .G₂ 1

example (i : Fin t.rank) : a.val i + 1 < t.rootOrder k i :=
  a.firstExcluded_lt_rootOrder i

#print axioms Weight.highestHomEquiv
#print axioms Weight.existsUnique_highestLift
#print axioms Weight.highestLift_surjective
#print axioms Weight.highestVector_vacuum_ne_zero
#print axioms Weight.highestQuotientVacuumIso
#print axioms QuantumGroup.Lusztig.BoundedHighest.tensor
