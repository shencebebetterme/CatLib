/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:36:24 +08:00
-/
import CatLib.FusionCategory.Grading.ComponentBimodule

/-! # Homogeneous bimodules and the balanced tensor functor -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory
open scoped Classical

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G) (g h : G)

example (m' m : γ.Component g) : γ.Component 1 :=
  ⟨m'.objᘁ ⊗ m.obj, γ.neutral_rightDual_tensor m' m⟩

example (m : γ.Component g) : γ.Component g⁻¹ :=
  ⟨ᘁm.obj, γ.leftDual_support m.property⟩

example :
    letI := γ.neutralFusionCategory
    FiniteSemisimpleBimoduleCategory k (γ.Component 1) (γ.Component 1) :=
  γ.componentBimodule g

example : (γ.balancedTensor g h).OuterActions (γ.Component 1) (γ.Component 1) :=
  RestrictedTensor.outer _ _ _ _ γ.tensor_support

example : rightExactBilinear k (γ.Component g) (γ.Component h) (γ.Component (g*h))
    (γ.balancedTensor g h).toFunctor := γ.balancedTensor_rightExact g h

example (faithful : Function.Surjective γ.degree) (X : γ.Component (g*h)) :
    ∃ (m : γ.Component g) (n : γ.Component h), Nonempty (Retract X.obj (m.obj ⊗ n.obj)) := by
  obtain ⟨m,n,⟨p⟩⟩ := γ.exists_retract_balancedTensor faithful g h X
  exact ⟨m,n,⟨p.map (γ.component k C (g*h)).ι⟩⟩

#print axioms CatLib.FusionGrading.rightDual_support
#print axioms CatLib.FusionGrading.leftDual_support
#print axioms CatLib.FusionGrading.componentBimodule
#print axioms CatLib.FusionGrading.balancedTensor_rightExact
#print axioms CatLib.FusionGrading.exists_retract_balancedTensor
