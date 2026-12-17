/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:42:55 +08:00
-/
import CatLib.CategoryTheory.Abelian.FiniteBimoduleLinear

/-! The linearity assertions of finite Eilenberg–Watts. -/

open CategoryTheory CatLib CatLib.FiniteEilenbergWatts
open scoped ModuleCat

universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A]

example : Preadditive (FiniteBimodule k A) := inferInstance
example : Linear k (FiniteBimodule k A) := inferInstance
example : (FiniteBimodule.forget k A).Linear k := inferInstance

example (M N : FiniteBimodule k A) (a : k) (f g : M ⟶ N) :
    (a • f + g).hom = a • f.hom + g.hom := rfl

example [FiniteDimensional k A] (M N : FiniteBimodule k A) :
    FiniteDimensional k (M ⟶ N) := inferInstance

variable [IsNoetherianRing A]

example : (evaluation k A).Additive := inferInstance
example : (evaluation k A).Linear k := inferInstance

example (F G : RightExactEnd k A) (α β : F ⟶ G) (r : k) :
    ((evaluation k A).map (r • α + β)).hom = r • α.hom.app (regular A) + β.hom.app (regular A) := rfl

#print axioms CatLib.FiniteBimodule.preadditive
#print axioms CatLib.FiniteBimodule.linear
#print axioms CatLib.FiniteBimodule.hom_finite
#print axioms CatLib.FiniteEilenbergWatts.evaluation_additive
#print axioms CatLib.FiniteEilenbergWatts.evaluation_linear
