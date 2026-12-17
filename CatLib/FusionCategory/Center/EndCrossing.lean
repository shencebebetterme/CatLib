/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.EndTensor
public import CatLib.TensorCategory.Center.EndCrossing

/-! # The crossing equation of the universal end

Evaluation identifies the tensor isomorphism by its action on a second tensor factor.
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

theorem leftEndEquiv_app {A T V : C} (g : A ⟶ T ⊗ inductionEnd V) (X : C) :
    (leftEndEquiv k A T V g).app X =
      g ▷ X ≫ (α_ T (inductionEnd V) X).hom ≫ T ◁ (endEvaluation k V).app X :=
  CentralEnd.leftEndEquiv_app (endPresentation k) g X

theorem rightEndEquiv_app {A T V : C} (g : A ⟶ inductionEnd V ⊗ T) (X : C) :
    (rightEndEquiv k A T V g).app X =
      g ▷ X ≫ (α_ (inductionEnd V) T X).hom ≫ (endEvaluation k V).app (T ⊗ X) ≫ (α_ T X V).hom :=
  CentralEnd.rightEndEquiv_app (endPresentation k) g X

end CatLib.FusionCenter
