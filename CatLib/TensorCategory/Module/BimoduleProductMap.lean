/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:52:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairChangeIsomorphism

/-! # Maps of bimodule tensor products

A triple of bimodule equivalences is a map of relative products if it
identifies their pairings up to a balanced, bilinear isomorphism. This
condition is invariant under changing representatives in any of the three
variables. The identity, composite and inverse laws hold before choosing
linear structures on the equivalences.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory BalancedBifunctor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
universe v u

variable {k : Type*} [Field k] {C D E M N P M' N' Q : Type*}
    [Category* C] [Category* D] [Category* E] [Category* M] [Category* N] [Category* P]
    [Category* M'] [Category* N'] [Category* Q]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    [MonoidalLeftAction C M'] [MonoidalRightAction D M']
    [MonoidalLeftAction D N'] [MonoidalRightAction E N']
    [MonoidalLeftAction C Q] [MonoidalRightAction E Q]
    [BimoduleCategory C D M'] [BimoduleCategory D E N'] [BimoduleCategory C E Q]
    [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
    [Abelian M'] [Abelian N'] [Abelian Q] [Linear k M'] [Linear k N'] [Linear k Q]
    (T : BimoduleTensorProduct.{v,u} k C D E M N P)
    (U : BimoduleTensorProduct.{v,u} k C D E M' N' Q)
    (J : BimoduleCategoryEquivalence C D M M')
    (L : BimoduleCategoryEquivalence D E N N')
    (K : BimoduleCategoryEquivalence C E P Q)

/-- The square `K(T(m,n)) ≅ U(J(m),L(n))` commutes compatibly with
the middle balancing and the two outer actions. -/
def IsProductMap : Prop :=
  (T.outer.postcompose K.functor).Isomorphic (U.outer.precompose J.functor L.functor)

/-- With linear equivalences the square identifies the two transported products. -/
theorem isProductMap_iff [J.functor.toFunctor.Linear k] [L.functor.toFunctor.Linear k]
    [K.functor.toFunctor.Linear k] :
    T.IsProductMap U J L K ↔
      (T.ofTargetEquivalence K).IsEquivalent (U.ofSourceEquivalence J L) := Iff.rfl

namespace IsProductMap

/-- Pulling back the inputs and pushing back the output produces a
product with the prescribed map to the original product. -/
theorem transport [J.functor.toFunctor.Linear k] [L.functor.toFunctor.Linear k]
    [K.functor.toFunctor.Linear k] [K.symm.functor.toFunctor.Linear k] :
    ((U.ofSourceEquivalence J L).ofTargetEquivalence K.symm).IsProductMap U J L K :=
  (U.ofSourceEquivalence J L).ofTargetEquivalence_symm_cancel K

/-- Identity equivalences preserve a product. -/
theorem refl :
    T.IsProductMap T (.refl C D M) (.refl D E N) (.refl C E P) := by
  have e : T.outer.Isomorphic (T.outer.postcompose (BimoduleFunctor.id C E P)) :=
    ⟨_, isLinearIso_of_trivialization T.outer (Iso.refl _)⟩
  exact e.symm.trans T.outer.precompose_id.symm

variable {T U J L K}

theorem isEquivalent (h : T.IsProductMap U J L K) [J.functor.toFunctor.Linear k]
    [L.functor.toFunctor.Linear k] [K.functor.toFunctor.Linear k] :
    (T.ofTargetEquivalence K).IsEquivalent (U.ofSourceEquivalence J L) := h

/-- A triple of naturally isomorphic equivalences induces the same square. -/
theorem of_iso {J' : BimoduleCategoryEquivalence C D M M'}
    {L' : BimoduleCategoryEquivalence D E N N'} {K' : BimoduleCategoryEquivalence C E P Q}
    (h : T.IsProductMap U J L K) (i : J.functor ≅ J'.functor) (j : L.functor ≅ L'.functor)
    (a : K.functor ≅ K'.functor) : T.IsProductMap U J' L' K' :=
  (T.outer.postcompose_iso a).symm.trans
    (OuterActions.Isomorphic.trans h (U.outer.precompose_iso i j))

/-- Invert all three equivalences, cancelling the resulting pairs via
the bimodule unit and counits. -/
theorem symm (h : T.IsProductMap U J L K) :
    U.IsProductMap T J.symm L.symm K.symm := by
  unfold IsProductMap at h
  have s := ((U.outer.precompose_comp J.functor L.functor J.inverse L.inverse).trans
    (U.outer.precompose_iso J.counitIso L.counitIso)).trans U.outer.precompose_id
  have t : ((T.outer.postcompose K.functor).postcompose K.inverse).Isomorphic T.outer :=
    ⟨_, (isLinearIso_postcompose_comp T.outer K.functor K.inverse).trans
      (isLinearIso_of_trivialization T.outer K.unitIso).symm⟩
  exact (((s.symm.trans (h.precompose J.inverse L.inverse).symm).postcompose K.inverse).trans
    ((T.outer.postcompose K.functor).precompose_postcompose J.inverse L.inverse K.inverse)).trans
    (t.precompose J.inverse L.inverse)

variable {M'' N'' R : Type*} [Category* M''] [Category* N''] [Category* R]
    [MonoidalLeftAction C M''] [MonoidalRightAction D M'']
    [MonoidalLeftAction D N''] [MonoidalRightAction E N'']
    [MonoidalLeftAction C R] [MonoidalRightAction E R]
    [BimoduleCategory C D M''] [BimoduleCategory D E N''] [BimoduleCategory C E R]
    [Abelian M''] [Abelian N''] [Abelian R] [Linear k M''] [Linear k N''] [Linear k R]
    {V : BimoduleTensorProduct.{v,u} k C D E M'' N'' R}
    {J' : BimoduleCategoryEquivalence C D M' M''}
    {L' : BimoduleCategoryEquivalence D E N' N''}
    {K' : BimoduleCategoryEquivalence C E Q R}

/-- Paste two squares of balanced pairings. -/
theorem trans (h : T.IsProductMap U J L K) (h' : U.IsProductMap V J' L' K') :
    T.IsProductMap V (J.trans J') (L.trans L') (K.trans K') := by
  unfold IsProductMap at h h'
  have t : ((T.outer.postcompose K.functor).postcompose K'.functor).Isomorphic
      (T.outer.postcompose (K.functor.comp K'.functor)) :=
    ⟨_, isLinearIso_postcompose_comp T.outer K.functor K'.functor⟩
  exact (((t.symm.trans (h.postcompose K'.functor)).trans
    (U.outer.precompose_postcompose J.functor L.functor K'.functor)).trans
    (h'.precompose J.functor L.functor)).trans
    (V.outer.precompose_comp J'.functor L'.functor J.functor L.functor)

end IsProductMap
end CatLib.BimoduleTensorProduct
