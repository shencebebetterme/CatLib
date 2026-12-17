/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:10:52 +08:00
-/
import CatLib.FusionCategory.Symmetric.OperatorBound

/-! The determinant test and its dimension consequence for positive symmetry. -/

open CategoryTheory MonoidalCategory CatLib FusionCenter
noncomputable section

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    {W : ℕ → C} {S : OperatorSystem ℂ W} (χ : S.Character)
    (X : C) (n : ℕ) (x : Fin n → OperatorFamily W X) (y : Fin n → OperatorFamily W (Xᘁ))
    (hx : ∀ i, x i ∈ S.space _) (hy : ∀ i, y i ∈ S.space _)
    (hxy : ∀ i j, χ.eval (((x i).product (y j)).pre (η_ X (Xᘁ))) = if i = j then 1 else 0)

include hx hy hxy in
example : antisymmetrizer ℂ X n ≠ 0 :=
  χ.antisymmetrizer_ne_zero (η_ X (Xᘁ)) n (by exact_mod_cast n.factorial_ne_zero) x y hx hy hxy

include hx hy hxy in
example (h : IsPositiveSymmetric C) (d : ℕ) (hd : symmetricDimension ℂ X = d) : n ≤ d :=
  χ.paired_bound h X d hd n x y hx hy hxy

#print axioms CatLib.OperatorSystem.Character.Test.extend_product
#print axioms CatLib.OperatorSystem.alternating_last
#print axioms CatLib.OperatorSystem.Character.exists_alternating_test
#print axioms CatLib.OperatorSystem.Character.antisymmetrizer_ne_zero
#print axioms CatLib.OperatorSystem.Character.pairing_bound
#print axioms CatLib.OperatorSystem.Character.paired_bound
