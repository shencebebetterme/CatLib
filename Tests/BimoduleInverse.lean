/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:54:10 +08:00
-/
import CatLib.TensorCategory.Module.BimoduleInverse

/-! Inverses inherit the two actions from an ordinary equivalence. -/

open CategoryTheory MonoidalCategory CatLib

variable {C D M N : Type*} [Category* C] [Category* D] [Category* M] [Category* N]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [MonoidalRightAction D M] [MonoidalRightAction D N]
    [BimoduleCategory C D M] [BimoduleCategory C D N]
    (T : BimoduleFunctor C D M N) [T.toFunctor.IsEquivalence]

example : T.asEquivalence.functor = T := rfl
example : T.asEquivalence.inverse.toFunctor = T.toFunctor.asEquivalence.inverse := rfl

#print axioms CatLib.BimoduleFunctor.inverse_interchange
#print axioms CatLib.BimoduleFunctor.inverse
#print axioms CatLib.BimoduleFunctor.asEquivalence
