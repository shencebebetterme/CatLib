/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:18:24 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ExtendAssociative

/-! # The signed Yoneda lift before imposing closedness

The degree of the map on the left in function notation is the sign
in the Leibniz rule. A shift in the other argument needs an explicit
cast between the two sums of natural numbers.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] (G : Comonad C)
local notation "P" => power (Comonad.toFunctor G)
local notation "T" => term (Comonad.toFunctor G)
local notation "R" => augmented (Comonad.ε G)
local notation "∂" => d (Comonad.ε G)
variable {X Y Z : C} (m n : ℕ)

/-- The lift of the counit acts as the identity. -/
theorem liftMap_counit (X : C) :
    liftMap G 0 (G.ε.app X) n = reindex G X (Nat.zero_add n) := by
  rw [liftMap_eq, extendAt_zero, coextend, G.right_counit, CategoryTheory.Functor.map_id,
    mul_zero, pow_zero, one_smul]
  exact comp_id _

variable [G.toFunctor.Additive]

/-- Signed Leibniz formula for composition with arbitrary cochains. -/
theorem liftMap_d (g : T (m+1) X ⟶ Y) :
    ∂ (m+n+1) X ≫ liftMap G m g n =
      (-1 : ℤ)^n • (reindex G X (Nat.succ_add m n).symm ≫
        liftMap G (m+1) (∂ (m+1) X ≫ g) n) +
        liftMap G m g (n+1) ≫ ∂ (n+1) Y := by
  rw [liftMap, liftMap, liftMap, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp]
  change (-1 : ℤ)^(n*m) • ((R X).d (m+n+1) ≫ _ ≫ _) = _
  rw [Augmented.d_castTerm_assoc]
  change (-1 : ℤ)^(n*m) • (_ ≫ ∂ (n+m+1) X ≫ extendAt G n m g) = _
  rw [extendAt_d, Preadditive.comp_add, Preadditive.comp_zsmul, smul_add,
    smul_smul, smul_smul, ← pow_add, ← pow_add, Nat.succ_mul,
    show n + n*(m+1) = n*m + 2*n by ring, pow_add _ (n*m) (2*n), pow_mul _ 2 n]
  simp only [reindex, Augmented.castTerm, assoc, eqToHom_trans_assoc, neg_one_sq, one_pow,
    mul_one]

end CatLib.Bar
