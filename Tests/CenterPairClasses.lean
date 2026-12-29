/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:14:19 +08:00
-/
import CatLib.FusionCategory.Morita.CenterFullyFaithful
import CatLib.FusionCategory.Finiteness.IndecomposableProduct

/-! # Closed central pairs and equivalence of semisimple bimodules -/

open CatLib CategoryTheory MonoidalCategory MonoidalOpposite Limits
open CatLib.FiniteSemisimpleBimoduleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 3072

universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type v} [Category.{v} C] [Category.{v} D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    (hc : IsIndecomposableMultitensorCategory C)
    (hd : IsIndecomposableMultitensorCategory D)

example (M N : NonzeroRepresentative k C D) :
    centerPairMap hc hd (nonzeroClass M) = centerPairMap hc hd (nonzeroClass N) ↔
      Nonempty (BimoduleCategoryEquivalence C D M.val.carrier N.val.carrier) :=
  (centerPairMap_injective hc hd).eq_iff.trans (nonzeroClass_eq_iff M N)

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction linearModule rightAdd in
include hc hd in
example (M N : FiniteSemisimpleBimoduleCategory.{v,v} k C D)
    (m : M.carrier) (hm : ¬ IsZero m)
    (H : (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ ⥤ (BimoduleFunctor C D N.carrier N.carrier)ᴹᵒᵖ)
    [H.Monoidal] [H.Additive] [H.Linear k] [H.IsEquivalence]
    (w : MonoidallyIsomorphic N.centerPair (M.centerPair ⋙ FusionCenter.mapEquivalence H)) :
    Nonempty (BimoduleCategoryEquivalence C D M.carrier N.carrier) :=
  M.equivalent_of_centerPair N hc hd m hm H w

example (h : ∀ (A B : Type v) [Category.{v} A] [Category.{v} B] [MonoidalCategory A]
      [MonoidalCategory B] (F : C ⥤ A × B) [F.Monoidal], F.IsEquivalence →
        (∀ X : A, IsZero X) ∨ (∀ X : B, IsZero X)) :
    IsIndecomposableMultitensorCategory C :=
  (indecomposable_iff_products k).mpr h

#print axioms CatLib.indecomposable_iff_products
#print axioms CatLib.LineatorRestriction.bimoduleEquivalence
#print axioms CatLib.EnvelopingAction.compare
#print axioms CatLib.EnvelopingAction.recover
#print axioms CatLib.FiniteSemisimpleBimoduleCategory.centerPairMap_injective

section
variable (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D))

example (P : ClosedCenterPair k C D) (M : NonzeroRepresentative k C D) :
    (centerPairEquiv hc hd nc nd).symm P.classOf = nonzeroClass M ↔
      P.IsEquivalent (closedPair hc hd M) :=
  centerPairEquiv_symm_classOf_iff hc hd nc nd P M

example (M : NonzeroRepresentative k C D) :
    centerPairEquiv hc hd nc nd (nonzeroClass M) = (closedPair hc hd M).classOf :=
  centerPairEquiv_nonzeroClass hc hd nc nd M

include nc nd in
example : Function.Bijective (centerPairMap (k := k) hc hd) :=
  (centerPairEquiv hc hd nc nd).bijective

include nc nd in
example (P : ClosedCenterPair k C D) :
    ∃ M : NonzeroRepresentative k C D, (closedPair hc hd M).classOf = P.classOf ∧
      ∀ N : NonzeroRepresentative k C D, (closedPair hc hd N).classOf = P.classOf →
        Nonempty (BimoduleCategoryEquivalence C D N.val.carrier M.val.carrier) :=
  ((classifiedBy_centerPair hc hd nc nd).exists_unique_iff P.classOf).mp trivial

#print axioms CatLib.FiniteSemisimpleBimoduleCategory.classifiedBy_centerPair

end

#print axioms CatLib.FiniteSemisimpleBimoduleCategory.centerPairEquiv
