/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:41:59 +08:00
-/
import CatLib.TensorCategory.Module.RestrictedProduct

/-! # The universal middle object of a balanced contraction -/

open CategoryTheory MonoidalCategory CatLib CatLib.RestrictedTensor
open scoped MonoidalLeftAction MonoidalRightAction

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
  (m n p q : C)

-- No semisimplicity assumptions are required for the duality calculation.
example (a : m ⊗ n ⟶ p ⊗ q) : ∃ (x : C) (f : m ⟶ p ⊗ x) (g : x ⊗ n ⟶ q),
    (f ⊗ₘ 𝟙 n) ≫ (α_ p x n).hom ≫ (𝟙 p ⊗ₘ g) = a :=
  ⟨pᘁ ⊗ m,insertDual m p,bend m n p q a,contract_bend a⟩
end

#print axioms BalancedBifunctor.contract_comp
#print axioms RestrictedTensor.mapPair_contract
#print axioms RestrictedTensor.mapPair_comp
#print axioms RestrictedTensor.naturality_pair
#print axioms RestrictedTensor.relativeProduct
#print axioms RestrictedTensor.bimoduleProduct
