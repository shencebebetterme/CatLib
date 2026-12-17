/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:44:24 +08:00
-/
import CatLib.FusionCategory.Grading.ComponentFactorSystem

/-! # Invertible bimodules, coherent products and the universal grading -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory
open scoped Classical
universe vT uT u v

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {G : Type*} [Group G]
    (γ : FusionGrading k C G) (hf : γ.IsFaithful)

example (g h : G) :
    BimoduleTensorProduct.{vT,uT} k (γ.Component 1) (γ.Component 1) (γ.Component 1)
      (γ.Component g) (γ.Component h) (γ.Component (g*h)) := γ.componentProduct hf g h

example (g : G) :
    InverseBimoduleCategories.{vT,uT} k (γ.Component 1) (γ.Component 1)
      (γ.Component g) (γ.Component g⁻¹) := γ.componentInversePair hf g

example (g : G) (m : γ.Component g) (n : γ.Component g⁻¹) :
    ((γ.componentInversePair.{vT,uT} hf g).left.tensor.obj.toFunctor.obj (m,n)).obj =
      m.obj ⊗ n.obj := rfl

example (g : G) :
    letI := γ.neutralFusionCategory
    InvertibleBimoduleClass.{u,v} k (γ.Component 1) (γ.Component 1) :=
  γ.componentClass hf g

example :
    letI := γ.neutralFusionCategory
    γ.componentClass hf 1 = InvertibleBimoduleClass.regular k (γ.Component 1) :=
  γ.componentClass_one hf

/-- The universal grading supplies its own faithful degree map. -/
example : (fusionUniversalGrading k C).ComponentFactorSystem.{vT,uT} :=
  (fusionUniversalGrading k C).componentFactorSystem (fusionUniversalGrading_faithful k C)

#print axioms CatLib.FusionGrading.componentProduct
#print axioms CatLib.FusionGrading.componentInversePair
#print axioms CatLib.FusionGrading.componentClass_one
#print axioms CatLib.FusionGrading.componentAssociator
#print axioms CatLib.FusionGrading.component_triangle
#print axioms CatLib.FusionGrading.component_pentagon
#print axioms CatLib.FusionGrading.componentFactorSystem
#print axioms CatLib.FusionGrading.component_obstruction₄_eq_zero
