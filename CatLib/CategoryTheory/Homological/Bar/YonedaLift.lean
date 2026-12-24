/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:22:05 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.LiftDifferential
public import CatLib.CategoryTheory.Homological.Bar.Lifting

/-! # The canonical Yoneda lifting for an additive comonad

A sign in each degree converts the graded commutation rule into
ordinary commutative squares, as required in FGS (19).
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (G : Comonad C)
local notation "P" => power (Comonad.toFunctor G)
local notation "T" => term (Comonad.toFunctor G)
variable {X X' Y Y' Z : C}

variable [Preadditive C]
local notation "R" => augmented (Comonad.ε G)
local notation "∂" => d (Comonad.ε G)

variable (m : ℕ) (g : term G.toFunctor (m+1) X ⟶ Y)

/-- The explicit map filling the square in degree `n`. -/
def liftMap (n : ℕ) : T (m+n+1) X ⟶ T (n+1) Y :=
  (-1 : ℤ)^(n*m) • ((R X).castTerm (Nat.add_comm m n) ≫ extendAt G n m g)

theorem liftMap_start : liftMap G m g 0 ≫ G.ε.app Y = g := by
  rw [liftMap, zero_mul, pow_zero, one_smul, assoc, extendAt_counit]
  simp only [Augmented.castTerm, eqToHom_trans_assoc, eqToHom_refl, id_comp]

variable [G.toFunctor.Additive]

theorem liftMap_step (hg : ∂ (m+1) X ≫ g = 0) (n : ℕ) :
    ∂ (m+n+1) X ≫ liftMap G m g n = liftMap G m g (n+1) ≫ ∂ (n+1) Y := by
  rw [liftMap, liftMap, Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  change (-1 : ℤ)^(n*m) • ((R X).d (m+n+1) ≫ _ ≫ _) = _
  rw [Augmented.d_castTerm_assoc]
  change (-1 : ℤ)^(n*m) • (_ ≫ ∂ (n+m+1) X ≫ extendAt G n m g) = _
  rw [extendAt_d, hg, extendAt_zero_map, zero_add, Preadditive.comp_zsmul,
    smul_smul, ← pow_add, Nat.succ_mul, assoc]
  simp only [reindex, Augmented.castTerm, eqToHom_trans_assoc]

/-- The bar cochain determines an actual lifting in every degree. -/
def yonedaLift (hg : ∂ (m+1) X ≫ g = 0) : (R X).Lifting (R Y) m g where
  map := liftMap G m g
  start := liftMap_start G m g
  step := liftMap_step G m g hg

end CatLib.Bar
