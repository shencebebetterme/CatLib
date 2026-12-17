/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:46:47 +08:00
-/
import CatLib.Modular.WZW.RibbonProjection

/-! # WZW labels in the ambient ribbon trace quotient -/

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section

section
variable (t : DynkinType) (k : ℕ) [BraidedCategory (t.WeightModules k)]

example : EssentiallySmall.{0} (t.WeightModules k) := inferInstance
example : Small.{0} (t.ambientCyclicTrace k).Label := inferInstance

example : RibbonCategory (t.AmbientQuotient k) := t.projectedRibbonCategory k

example (X : t.AmbientQuotient k) :
    letI := t.projectedTensorCategory k
    IsFiniteSemisimple X :=
  t.projected_semisimple k X

example (X : t.RibbonAmbient k) (z : ℂ)
    (h : (t.weightBalancing k).θ.hom.app X.obj = z • 𝟙 X.obj) :
    (t.projectedRibbon k).θ.hom.app ((t.ambientProjection k).obj X) =
      z • 𝟙 ((t.ambientProjection k).obj X) :=
  t.projected_twist k X z h

example (a : Weight t k) (h : a.IsMinuscule) : Simple (a.projectedMinuscule h) := inferInstance

example : {a : Weight t k // a.IsMinuscule} ↪ SimpleClass (t.AmbientQuotient k) :=
  Weight.projectedMinusculeClasses t k

end

variable (k : ℕ)
example : RibbonCategory (DynkinType.AmbientQuotientA1 k) := inferInstance
example : TensorCategory ℂ (DynkinType.AmbientQuotientA1 k) :=
  DynkinType.projectedTensorCategoryA1 k

example : Weight (.A 1) k ↪ SimpleClass (DynkinType.AmbientQuotientA1 k) :=
  Weight.projectedAlcoveClassesA1 k

example (a : Weight (.A 1) k) : Simple a.projectedAlcoveA1 := inferInstance

example (a : Weight (.A 1) k) :
    ((DynkinType.projectedRibbonA1 k).trace (𝟙 a.projectedAlcoveA1)).asHom =
      (a.qdim : ℂ) • 𝟙 (𝟙_ (DynkinType.AmbientQuotientA1 k)) :=
  a.projectedAlcoveA1_dimension

#print axioms QuantumGroup.Lusztig.WeightModule.essentiallySmall
#print axioms DynkinType.projected_semisimple_A1
#print axioms Weight.projectedMinusculeClasses
#print axioms Weight.projectedAlcoveClassesA1
#print axioms Weight.projectedAlcoveA1_dimension
