/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:09:47 +08:00
-/
import CatLib.CategoryTheory.Monoidal.OperatorRealization

/-! # Detecting a nonzero contraction by a commuting pair -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib CatLib.OperatorDuality

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
    [RigidCategory C] [Preadditive C] [MonoidalPreadditive C]
    {U V X : C} (l : U ⟶ U ⊗ X) (r : V ⊗ X ⟶ V)

example (hl : l ≫ l ▷ X ≫ rightSwap X U = l ≫ l ▷ X)
    (hr : rightSwap X V ≫ r ▷ X ≫ r = r ▷ X ≫ r) (z : U ⟶ V) (hz : l ≫ z ▷ X ≫ r ≠ 0) :
    ∃ (W : C) (a : W ⊗ X ⟶ W) (b : W ⊗ (Xᘁ : C) ⟶ W) (v : 𝟙_ C ⟶ W),
      OperatorsCommute a a ∧ OperatorsCommute b b ∧ OperatorsCommute a b ∧
      v ≫ operatorValue (operatorProduct a b) (η_ X (Xᘁ)) ≠ 0 := by
  obtain ⟨W,a,b,ι,aa,bb,ab,inj,zero,h⟩ := exists_commuting_operators l r hl hr
  refine ⟨W,a,b,ι z,aa,bb,ab,?_⟩
  rw [← h, ← zero]
  exact fun e => hz (inj e)

#print axioms curry_swap
#print axioms commute_of_coaction
#print axioms commute_self_of_coaction
#print axioms value_cup
#print axioms coactLeft_symmetric
#print axioms post_commute
#print axioms post_pre
#print axioms pre_symmetric
#print axioms points_contraction
#print axioms exists_commuting_operators
