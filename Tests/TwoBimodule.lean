/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:15:42 +08:00
-/
import CatLib.TwoCategory.TwoVect.Bimodule.Product

/-! Client tests for relative products in 2Vect. -/

open CategoryTheory MonoidalCategory CatLib CatLib.TwoCategory
open CatLib.TwoCategory.TwoVect
open scoped MonoidalLeftAction MonoidalRightAction
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A B C M Z : TwoVect.{u,u+1} k}

example (R : TwoVect.Algebra A) :
    letI := R.monoidal
    InternalBimodule A A :=
  R.regularBimodule

variable [MonoidalCategory A.carrier] [MonoidalCategory B.carrier]
  [MonoidalCategory C.carrier]

example (P : InternalBimodule A B) (a : A) (m : P.space) (b : B) :
    a ⊙ₗ (m ⊙ᵣ b) ≅ (a ⊙ₗ m) ⊙ᵣ b := P.crossing a m b

example (P : InternalBimodule A B) (Q : InternalBimodule B C)
    (T : InternalBimodule.Product P Q) :
    (T.result.space ⟶ Z) ≌
      RightExactBalancedFunctor B.carrier P.space.carrier Q.space.carrier Z.carrier k :=
  T.relative.homEquivalence Z

example (R : InternalRightAction B M) :
    letI := R.action
    R.regularProduct.exterior ≅ R.act := R.exteriorIso

example (R : InternalRightAction B M) :
    letI := R.action
    ∀ T : RelativeProduct B M B, T.exterior ≫ (R.unitor T).hom ≅ R.act :=
  R.unitorExterior

#print axioms TwoVect.Algebra.regularBimodule
#print axioms InternalBimodule.crossing
#print axioms InternalBimodule.rightUnit
#print axioms InternalBimodule.productRegular
#print axioms InternalRightAction.unitorExterior
#print axioms RelativeProduct.homEquivalence
#print axioms RelativeProduct.existsUnique_cell
#print axioms RelativeProduct.factor
#print axioms RelativeProduct.comparisonExterior
