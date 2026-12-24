/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 07:51:31 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.FreeCycles
public import CatLib.CategoryTheory.Homological.Bar.Outermost
public import CatLib.CategoryTheory.Homological.Bar.LiftAdditive

/-! # The signed contraction on free tests

This is GHS (2.17)–(2.18) when the comonad is additive.
The unsigned filling argument in `FreeCycles` is independent of it.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] (T : Comonad C) [Preadditive C]
local notation "G" => T.toFunctor
local notation "ε" => T.ε

variable {V X : C}

/-- Apply the comonad to the test map and precompose with comultiplication. -/
def freeHomotopy (n : ℕ) (f : T.obj V ⟶ term G n X) : T.obj V ⟶ term G (n+1) X :=
  (-1 : ℤ)^n • (coextend T f ≫ (outer G n X).hom)

theorem freeHomotopy_zero (f : T.obj V ⟶ X) :
    freeHomotopy T (X := X) 0 f ≫ T.ε.app X = f := by
  rw [freeHomotopy, pow_zero, one_smul, outer, Iso.refl_hom, comp_id]
  exact coextend_counit T f

variable [T.toFunctor.Additive]

theorem freeHomotopy_add (n : ℕ) (f g : T.obj V ⟶ term G n X) :
    freeHomotopy T n (f + g) = freeHomotopy T n f + freeHomotopy T n g := by
  simp only [freeHomotopy, coextend, CategoryTheory.Functor.map_add,
    Preadditive.comp_add, Preadditive.add_comp, smul_add]

theorem freeHomotopy_contract (n : ℕ) (f : T.obj V ⟶ term G (n+1) X) :
    freeHomotopy T (n+1) f ≫ d ε (n+1) X + freeHomotopy T n (f ≫ d ε n X) = f := by
  rw [freeHomotopy, freeHomotopy, Preadditive.zsmul_comp, assoc,
    outer_d, Preadditive.comp_add, Preadditive.comp_zsmul, coextend_counit,
    smul_add, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  rw [coextend, coextend, CategoryTheory.Functor.map_comp, assoc, assoc, assoc,
    pow_succ, mul_neg_one, neg_smul]
  abel

end CatLib.Bar
