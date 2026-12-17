/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:54:02 +08:00
-/
import CatLib.Modular.WZW.TypeOne
import CatLib.Modular.WZW.ProjectedTwist

/-! # Type-one representations and the trace quotient -/

open CatLib CatLib.WZW CatLib.QuantumGroup.Lusztig CategoryTheory MonoidalCategory
noncomputable section

variable {t : DynkinType} {k : ℕ} (a b : Weight t k)

example : Simple a.integrableModule := inferInstance
example : Simple a.alcoveModule.obj := inferInstance
example : Abelian (t.TypeOneModules k) := inferInstance
example : RigidCategory (t.TypeOneModules k) := inferInstance
example : (t.typeOnePivotal k).IsTraceSpherical := t.typeOneTraceSpherical k
example : (a.alcoveModule ⊗ b.alcoveModule).HasIntegralWeights :=
  a.alcoveModule_integral.tensor b.alcoveModule_integral
example (e : a.integrableModule ≅ b.integrableModule) : a = b :=
  (a.integrableModule_iso_iff b).mp ⟨e⟩

example (k : ℕ) (a : Weight (.A 1 le_rfl) k) :
    (DynkinType.projectedRibbonA1 k).θ.hom.app a.projectedAlcoveA1 = a.twist • 𝟙 a.projectedAlcoveA1 :=
  a.projectedAlcoveA1_twist

#print axioms coproduct_toralBinomial
#print axioms TypeOne.closed
#print axioms TypeOne.forget_tensor
#print axioms TypeOne.fullyFaithful
#print axioms DynkinType.typeOneTraceSpherical
#print axioms Weight.integrableClasses
#print axioms Weight.projectedAlcoveA1_twist
