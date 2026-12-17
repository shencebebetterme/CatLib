/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:58:12 +08:00
-/
import CatLib.FusionCategory.Grading.TaggedModels

/-! Client checks for orthogonal families of categories and actual fusion gradings. -/

open CategoryTheory CatLib MonoidalCategory
noncomputable section

section General
variable {k : Type*} [Field k] {H G : Type*} [Category* H] [MonoidalCategory H]
  [Preadditive H] [Linear k H] [MonoidalPreadditive H] [MonoidalLinear k H] [Group G]
  (d : H → G) (mul : ∀ X Y, d (X ⊗ Y) = d X * d Y)
  (orth : ∀ {X Y : H} (f : X ⟶ Y), d X ≠ d Y → f = 0)
  (models : ∀ g, GradedAdjoints.FiniteModel k (GradedAdjoints.fiber d g).FullSubcategory)

include mul orth models in
example (X : H) : ∃ L R : H ⥤ H, Nonempty (L ⊣ tensorRight X) ∧ Nonempty (tensorRight X ⊣ R) := by
  obtain ⟨a,b⟩ := GradedAdjoints.tensorRight_adjoints k d mul orth models X
  exact ⟨_,_,⟨Adjunction.ofIsRightAdjoint _⟩,⟨Adjunction.ofIsLeftAdjoint _⟩⟩

end General

section Fusion
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
  [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)

example (g : G) : γ.Component g ≌
    (GradedAdjoints.fiber (fun X : γ.Homogeneous => X.degree) g).FullSubcategory :=
  (γ.taggedModel g).equiv

example (X : γ.Homogeneous) : (tensorRight X).IsLeftAdjoint :=
  (γ.homogeneous_tensorRight_adjoints X).1

example (X : γ.Homogeneous) : (tensorLeft X).IsRightAdjoint :=
  (γ.homogeneous_tensorLeft_adjoints X).2
end Fusion

#print axioms GradedAdjoints.FiniteModel.adjoints
#print axioms GradedAdjoints.representableBy
#print axioms GradedAdjoints.corepresentableBy
#print axioms GradedAdjoints.adjoints
#print axioms GradedAdjoints.tensorRight_adjoints
#print axioms GradedAdjoints.tensorLeft_adjoints
#print axioms FusionGrading.taggedModel
#print axioms FusionGrading.homogeneous_tensorRight_adjoints
#print axioms FusionGrading.homogeneous_tensorLeft_adjoints
