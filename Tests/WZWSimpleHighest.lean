/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:03:45 +08:00
-/
import CatLib.Modular.WZW.SimpleHighest
import CatLib.Modular.WZW.Multiplicity

/-! # Classification on realizable WZW labels -/

open CatLib CatLib.WZW CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig CategoryTheory
noncomputable section
variable {t : DynkinType} {k : ℕ} (a : Weight t k) (ha : Realizable (t.quantumDatum k) a.val)

example : Simple (a.simpleModule ha) := inferInstance
example : Function.Surjective (ModuleRep.linear (a.simpleProjection ha)).hom :=
  a.simpleProjection_surjective ha
example (h : a.IsMinuscule) : a.simpleModule ha ≅ a.minusculeModule h :=
  a.simpleIsoMinuscule ha h

example : Weight (.A 2) 3 ↪ SimpleClass ((DynkinType.A 2).WeightModules 3) :=
  Weight.simpleClassesA 2 (by decide) 3

example : Simple (A2Adjoint.adjoint.simpleModule A2Adjoint.adjoint.realizable_A) :=
  A2Adjoint.adjoint.simple_simpleModule _

#print axioms Weight.highest_line
#print axioms Weight.label_unique
#print axioms Weight.existsUnique_topIso
#print axioms Weight.simpleProjection_surjective
#print axioms Weight.simpleClassesA
