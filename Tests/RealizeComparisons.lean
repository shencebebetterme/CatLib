/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:36:53 +08:00
-/
import CatLib.FusionCategory.Grading.RealizeComparisons

/-! # Prescribing the multiplication isomorphisms on the center -/

open CategoryTheory MonoidalCategory CatLib
open scoped MonoidalRightAction
noncomputable section
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] (P : PicardMultiplication k G C)
    (t : P.centerRepresentatives.Comparisons)

example (g : G) : (P.realizing t).piece g = P.piece g := rfl

example : (P.realizing t).centerRepresentatives = P.centerRepresentatives := rfl

example (g h : G) (Z : Center C) (m : (P.piece g).carrier) (n : (P.piece h).carrier) :
    let U := (P.realizing t).product g h
    let p := U.tensor.obj.toFunctor.obj (m,n)
    (U.outer.centralIso (P.translationFor g) (P.translationFor h) Z m n).hom ≫
      p ⊴ᵣ (t.cmp h⁻¹ g⁻¹ (g*h)⁻¹ (mul_inv_rev g h).symm Z).f =
        ((P.translationFor (g*h)).iso Z p).hom :=
  P.realizing_spec t g h Z m n

example (h : P.obstruction₃ = 0) :
    ∃ t : P.centerRepresentatives.Comparisons,
      t.Associative ∧ (P.realizing t).RealizesComparisons t :=
  P.exists_realization_of_obstruction₃_eq_zero h

#print axioms ModuleFunctor.ofRightLinear
#print axioms ModuleFunctor.toRightLinear
#print axioms BimoduleTensorProduct.ofTargetEquivalence
#print axioms BalancedBifunctor.OuterActions.centralIso_postcompose
#print axioms FiniteSemisimpleBimoduleCategory.reindexTranslation_app
#print axioms BimoduleTensorProduct.exists_realizing_equivalence
#print axioms BimoduleTensorProduct.exists_realizing_product
#print axioms PicardMultiplication.realizing_spec
#print axioms PicardMultiplication.exists_realization_of_obstruction₃_eq_zero
