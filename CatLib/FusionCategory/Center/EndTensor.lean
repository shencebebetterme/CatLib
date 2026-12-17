/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.EndLift
public import CatLib.TensorCategory.Center.EndTensor

/-! # Tensoring the central induction end

Rigidity lets a tensor factor pass to either side of the representing end.
Both resulting objects represent the same families of natural maps.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CatLib CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
  [MonoidalPreadditive C] [IsMultifusionCategory k C] [Fintype (SimpleClass C)]

set_option backward.isDefEq.respectTransparency false

/-- Pulling a tensor factor on the left through the universal property of the end. -/
def leftEndEquiv (A T V : C) :
    (A ⟶ T ⊗ inductionEnd V) ≃ (tensorLeft A ⟶ tensorRight V ⋙ tensorLeft T) :=
  CentralEnd.leftEndEquiv (endPresentation k) A T V

/-- Pulling a tensor factor on the right through the universal property of the end. -/
def rightEndEquiv (A T V : C) :
    (A ⟶ inductionEnd V ⊗ T) ≃ (tensorLeft A ⟶ tensorRight V ⋙ tensorLeft T) :=
  CentralEnd.rightEndEquiv (endPresentation k) A T V

theorem leftEndEquiv_precomp {A B T V : C} (f : A ⟶ B) (g : B ⟶ T ⊗ inductionEnd V) :
    leftEndEquiv k A T V (f ≫ g) = (curriedTensor C).map f ≫ leftEndEquiv k B T V g :=
  CentralEnd.leftEndEquiv_precomp (endPresentation k) f g

theorem rightEndEquiv_precomp {A B T V : C} (f : A ⟶ B) (g : B ⟶ inductionEnd V ⊗ T) :
    rightEndEquiv k A T V (f ≫ g) = (curriedTensor C).map f ≫ rightEndEquiv k B T V g :=
  CentralEnd.rightEndEquiv_precomp (endPresentation k) f g

/-- Each tensor factor commutes up to isomorphism with the induction end.
Both Hom bijections are natural in the test object, so they determine object isomorphisms. -/
def endCrossingIso (T V : C) : inductionEnd V ⊗ T ≅ T ⊗ inductionEnd V :=
  CentralEnd.endCrossingIso (endPresentation k) T V

/-- The crossing corresponds to evaluation of the identity under the two representing
bijections. -/
theorem endCrossingIso_spec (T V : C) :
    leftEndEquiv k _ T V (endCrossingIso k T V).hom = rightEndEquiv k _ T V (𝟙 _) :=
  CentralEnd.endCrossingIso_spec (endPresentation k) T V

end CatLib.FusionCenter
