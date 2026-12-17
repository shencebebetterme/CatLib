/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:03:14 +08:00
-/
import CatLib.FusionCategory.Grading.ComponentEquivalence

/-! Client checks for recognition of homogeneous components on their simple objects. -/

open CategoryTheory CatLib
open scoped Classical
noncomputable section

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

section General
variable {H : Type*} [Category* H] [Preadditive H] [Linear k H]
  (d : H → G) (J : H ⥤ C) [J.Additive] [J.Linear k] (ff : J.FullyFaithful)
  (h : ∀ X, γ.component k C (d X) (J.obj X))
  (models : ∀ g, GradedAdjoints.FiniteModel k (GradedAdjoints.fiber d g).FullSubcategory)
  (lifts : ∀ i : SimpleClass C, ∃ X, Nonempty (i.rep ≅ J.obj X)) (g : G)

example : (γ.componentEquivalence d J ff h models lifts g).functor.Linear k := inferInstance

example : (γ.componentEquivalence d J ff h models lifts g).functor.Additive := inferInstance

example (X : (GradedAdjoints.fiber d g).FullSubcategory) :
    ((γ.componentEquivalence d J ff h models lifts g).functor.obj X).obj = J.obj X.obj := by simp

example {X Y : (GradedAdjoints.fiber d g).FullSubcategory} (f : X ⟶ Y) :
    ((γ.componentEquivalence d J ff h models lifts g).functor.map f).hom = J.map f.hom := by simp

end General

/-- Applying the criterion to the tagged union reconstructs the original component. -/
example (g : G) :
    (GradedAdjoints.fiber (fun X : γ.Homogeneous => X.degree) g).FullSubcategory ≌ γ.Component g :=
  γ.componentEquivalence (fun X : γ.Homogeneous => X.degree) γ.homogeneousInclusion
    (fullyFaithfulInducedFunctor _) (fun X => X.member) γ.taggedModel
    (fun i => ⟨γ.tagSimple i,⟨Iso.refl _⟩⟩) g

#print axioms essSurj_of_simple_lifts
#print axioms GradedAdjoints.FiniteModel.essSurj_of_simples
#print axioms FusionGrading.degree_of_simple_lift
#print axioms FusionGrading.componentFunctorEssSurj
#print axioms FusionGrading.componentEquivalence
