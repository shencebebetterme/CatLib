/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:20:20 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.LiftAdditive

/-! # Signed commutation of the lifted cochain with the bar boundary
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

variable [Preadditive C] [G.toFunctor.Additive]

attribute [local instance] powerAdditive
variable (n m : ℕ)

theorem extendAt_d_zero (g : G.obj X ⟶ Y) :
    d G.ε (n+1) X ≫ extendAt G n 0 g =
      extendAt G n 1 (d G.ε 1 X ≫ g) +
        extendAt G (n+1) 0 g ≫ d G.ε (n+1) Y := by
  rw [extendAt_zero, extendAt_zero, extendAt_succ, extendAt_zero,
    d_succ, d_succ G.ε n Y, Preadditive.sub_comp, Preadditive.comp_sub]
  erw [natural G.ε n (coextend G g)]
  rw [map_succ (f := G.ε.app X), ← CategoryTheory.Functor.map_comp, coextend_d,
    CategoryTheory.Functor.map_add, ← CategoryTheory.Functor.map_comp, coextend_counit,
    add_sub_assoc]
  rfl

/-- Change just the index of a bar source. -/
def reindex (X : C) {i j : ℕ} (h : i = j) : T (i+1) X ⟶ T (j+1) X :=
  eqToHom (congrArg (fun l => T (l+1) X) h)

/-- Leibniz rule before imposing the cocycle equations. The sign comes
from crossing the first `m` faces. -/
theorem extendAt_d (g : T (m+1) X ⟶ Y) :
    d G.ε (n+m+1) X ≫ extendAt G n m g =
      extendAt G n (m+1) (d G.ε (m+1) X ≫ g) +
        (-1 : ℤ)^m • (reindex G X (Nat.succ_add n m).symm ≫ extendAt G (n+1) m g ≫ d G.ε (n+1) Y) := by
  induction m generalizing X with
  | zero =>
    simp only [pow_zero, one_smul, reindex, eqToHom_refl, id_comp]
    exact extendAt_d_zero G n g
  | succ m ih =>
    rw [d_succ, d_succ G.ε (m+1) X, Preadditive.sub_comp, Preadditive.sub_comp, extendAt_sub]
    erw [extendAt_map G n (m+1) (G.ε.app X) g]
    erw [ih (X := G.obj X) g]
    rw [pow_succ, mul_neg_one, neg_smul, sub_add_eq_sub_sub, sub_eq_add_neg]
    rfl

end CatLib.Bar
