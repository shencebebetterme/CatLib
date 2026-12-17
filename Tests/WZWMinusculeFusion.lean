/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:10:12 +08:00
-/
import CatLib.Modular.WZW.MinusculeTensor
import CatLib.Modular.WZW.A2Adjoint
import CatLib.Modular.WZW.ClassicalHighest

/-! # A₂ at level three and simple modules for all classical types -/

open CatLib CatLib.WZW CatLib.QuantumGroup.Lusztig CategoryTheory MonoidalCategory
noncomputable section

example (t : DynkinType) (k : ℕ) (h : t.IsClassical) :
    Weight t k ↪ SimpleClass (t.WeightModules k) := Weight.classicalSimpleClasses t k h

private def v : Weight (.A 2) 3 := ⟨![1,0], by decide⟩
private def w : Weight (.A 2) 3 := ⟨![0,1], by decide⟩

private theorem mv : v.IsMinuscule := by decide
private theorem mw : w.IsMinuscule := by decide

private theorem top : (DynkinType.A 2).verlinde 3 v w A2Adjoint.adjoint = 1 :=
  v.verlinde_minuscule_top mv w _ (by decide)

example : IsSubquotientOf
    (A2Adjoint.adjoint.simpleModule A2Adjoint.adjoint.realizable_A)
    (v.minusculeModule mv ⊗ w.minusculeModule mw) := by
  obtain ⟨_,h⟩ := (v.verlinde_minuscule_pair_iff w A2Adjoint.adjoint mv mw).mp top
  exact h

#print axioms Weight.realizable_classical
#print axioms Weight.classicalSimpleClasses
#print axioms Weight.verlinde_minuscule
#print axioms Weight.verlinde_minuscule_pair_iff
#print axioms top
