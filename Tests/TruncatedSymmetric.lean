/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:02:41 +08:00
-/
import CatLib.CategoryTheory.Monoidal.TruncatedSymmetric
import CatLib.FusionCategory.Symmetric.PowerVanishing

/-! # Commuting creations and detection of symmetric powers -/

open CategoryTheory MonoidalCategory CatLib CatLib.TruncatedSymmetric

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
attribute [local instance] Abelian.hasFiniteBiproducts

example (X : C) (n : ℕ) : OperatorsCommute (raise ℂ X n) (raise ℂ X n) :=
  raise_comm ℂ X n

example (p : IsPositiveSymmetric C) (X : C) (hx : ¬ Limits.IsZero X) (n : ℕ) :
    (step ℂ X n)^[n] (𝟙 _) ≠ 0 :=
  iterate_ne_zero ℂ X n (p.symmetrizer_ne_zero X hx n)

#print axioms operatorProduct_natural
#print axioms operatorValue_product
#print axioms OperatorsCommute.product_left
#print axioms symmetrizer_absorb
#print axioms absorb_symmetrizer
#print axioms lower_comm
#print axioms raise_comm
#print axioms diagonal
#print axioms iterate_ne_zero
