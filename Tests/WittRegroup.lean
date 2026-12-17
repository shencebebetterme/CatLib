/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:21:57 +08:00
-/
module

import CatLib.FusionCategory.Witt.Regroup
import CatLib.FusionCategory.Witt.Product

/-! # Reassociation in an actual iterated Deligne model -/

noncomputable section
open CatLib CatLib.Witt

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X Y Z : Model k)

/-- Exchanging the factors keeps the chosen category `X ⊠ Y`. -/
example : Product Y X (X.tensor Y) := (X.tensorProduct Y).swap

/-- The regrouped embedding into `(X ⊠ Y) ⊠ Z` has a complementary `Y ⊠ Z`. -/
example : ∃ T : Model k, Nonempty (Product Y Z T) ∧
    Nonempty (Product X T ((X.tensor Y).tensor Z)) :=
  (X.tensorProduct Y).regroup ((X.tensor Y).tensorProduct Z)

/-- Test the opposite direction on `X ⊠ (Y ⊠ Z)`. -/
example : ∃ U : Model k, Nonempty (Product X Y U) ∧
    Nonempty (Product U Z (X.tensor (Y.tensor Z))) :=
  (Product.regroup_iff _ _ _ _).mpr
    ⟨Y.tensor Z, ⟨Y.tensorProduct Z⟩, ⟨X.tensorProduct (Y.tensor Z)⟩⟩

#print axioms CatLib.Witt.Product.swap
#print axioms CatLib.Witt.Product.centralizes_comp_iff
#print axioms CatLib.Witt.Product.regroup
#print axioms CatLib.Witt.Product.regroup_iff
