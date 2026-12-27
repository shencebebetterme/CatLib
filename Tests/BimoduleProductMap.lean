/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:53:07 +08:00
-/
import CatLib.TensorCategory.Module.BimoduleProductMap

open CategoryTheory MonoidalCategory CatLib CatLib.BimoduleTensorProduct
universe v u
variable {k : Type*} [Field k] {C M N P : Type*}
    [Category* C] [MonoidalCategory C] [Category* M] [Category* N] [Category* P]
    [MonoidalLeftAction C M] [MonoidalRightAction C M] [BimoduleCategory C C M]
    [MonoidalLeftAction C N] [MonoidalRightAction C N] [BimoduleCategory C C N]
    [MonoidalLeftAction C P] [MonoidalRightAction C P] [BimoduleCategory C C P]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    (T U : BimoduleTensorProduct.{v,u} k C C C M N P)
    (J : BimoduleCategoryEquivalence C C M M) (L : BimoduleCategoryEquivalence C C N N)
    (K : BimoduleCategoryEquivalence C C P P)

-- Paste with the inverse and replace the three composites by the identities.
example (h : T.IsProductMap U J L K) :
    T.IsProductMap T (.refl C C M) (.refl C C N) (.refl C C P) :=
  (h.trans h.symm).of_iso J.unitIso.symm L.unitIso.symm K.unitIso.symm

example [J.functor.toFunctor.Linear k] [L.functor.toFunctor.Linear k]
    [K.functor.toFunctor.Linear k] [K.symm.functor.toFunctor.Linear k] :
    (((U.ofSourceEquivalence J L).ofTargetEquivalence K.symm).ofTargetEquivalence K).IsEquivalent
      (U.ofSourceEquivalence J L) :=
  (IsProductMap.transport U J L K).isEquivalent

#print axioms IsProductMap.refl
#print axioms IsProductMap.trans
#print axioms IsProductMap.symm
#print axioms IsProductMap.of_iso
#print axioms IsProductMap.transport
