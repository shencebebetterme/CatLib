/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:40:36 +08:00
-/
import CatLib.Modular.WZW

/-! # Simple modules for the entire alcove, including exceptional types -/

open CatLib CatLib.WZW CatLib.QuantumGroup.Lusztig CategoryTheory
noncomputable section
variable {t : DynkinType} {k : ℕ} (a b : Weight t k)

example : Simple a.alcoveModule := inferInstance
example : a.alcoveModule.HasIntegralWeights := a.alcoveModule_integral
example : GradedHighest a.val a.alcoveModule a.alcoveVector := a.alcoveVector_highest
example : Function.Surjective (ModuleRep.linear a.alcoveProjection).hom :=
  a.alcoveProjection_surjective
example (hne : a ≠ b) (f : a.alcoveModule ⟶ b.alcoveModule) : f = 0 :=
  a.alcoveModule_hom_eq_zero hne f
example (e : a.alcoveModule ≅ b.alcoveModule) : a = b := (a.alcoveModule_iso_iff b).mp ⟨e⟩
example (t : DynkinType) (k : ℕ) : Weight t k ↪ SimpleClass (t.WeightModules k) :=
  Weight.alcoveClasses t k

example (k : ℕ) (a : Weight .E₈ k) : Simple a.alcoveModule := inferInstance
example (k : ℕ) (a : Weight .F₄ k) : a.highestVector ≠ 0 := a.highestVector_ne_zero

#print axioms Weight.realizable
#print axioms Weight.alcoveModule_integral
#print axioms Weight.alcoveProjection_surjective
#print axioms Weight.alcoveClasses
