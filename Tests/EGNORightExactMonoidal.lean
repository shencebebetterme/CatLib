/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:40:59 +08:00
-/
import CatLib.CategoryTheory.Abelian.RightExactMonoidal

open CategoryTheory CategoryTheory.MonoidalCategory CatLib

variable (k : Type*) [Field k] (C : Type*) [Category* C] [Abelian C] [Linear k C]
    (F G : RightExactLinearFunctor k C C)

example : (F ⊗ G).obj = G.obj ⋙ F.obj := rfl
example (X : C) : (F ⊗ G).obj.obj X = F.obj.obj (G.obj.obj X) := rfl
example : (𝟙_ (RightExactLinearFunctor k C C)).obj = 𝟭 C := rfl
example : MonoidalLinear k (RightExactLinearFunctor k C C) := inferInstance

-- The inclusion uses the same tensor order on the ambient category.
attribute [local instance] compositionMonoidalCategory

noncomputable example : (rightExactLinear k C C).ι.Monoidal := inferInstance

#check RightExactLinearFunctor.tensor_obj
#check RightExactLinearFunctor.tensorUnit_obj
#check RightExactLinearFunctor.tensorHom_hom
#print axioms RightExactLinearFunctor.monoidalCategory
#print axioms RightExactLinearFunctor.inclusionMonoidal
#print axioms RightExactLinearFunctor.monoidalLinear
