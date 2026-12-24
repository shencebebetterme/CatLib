/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:02:22 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.FirstKernel

/-! # Removing the first variable of a normalized cocycle

Restrict along the inclusion of the kernel of the augmentation
and include the sign from the block formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bar
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Preadditive C] (G : Comonad C)
local notation "∂" => d (Comonad.ε G)
local notation "P" => power (Comonad.toFunctor G)
local notation "T" => term (Comonad.toFunctor G)
variable {X Y Z W : C} {m n i : ℕ}
variable [HasKernels C]

attribute [local instance] powerAdditive

def peel (n : ℕ) (f : T (n+2) X ⟶ Y) : T (n+1) (kernel (G.ε.app X)) ⟶ Y :=
  (-1 : ℤ)^n • ((P (n+1)).map (kernel.ι (G.ε.app X)) ≫ f)

theorem peel_normalized (f : T (n+2) X ⟶ Y) (hf : Normalized G (n+1) f) :
    Normalized G n (peel G n f) :=
  (Normalized.pre hf.1 (kernel.ι (G.ε.app X))).zsmul _

variable [G.toFunctor.Additive]

theorem peel_closed (f : T (n+2) X ⟶ Y) (hf : ∂ (n+2) X ≫ f = 0) :
    ∂ (n+1) (kernel (G.ε.app X)) ≫ peel G n f = 0 := by
  rw [d_succ, Preadditive.sub_comp, sub_eq_zero] at hf
  rw [peel, Preadditive.comp_zsmul, ← assoc, ← natural G.ε, assoc, ← hf,
    ← assoc, ← CategoryTheory.Functor.map_comp, kernel.condition,
    CategoryTheory.Functor.map_zero, zero_comp, smul_zero]

theorem kernelCycle_peel (f : T (n+2) X ⟶ Y) (hf : Normalized G (n+1) f) :
    extendAt G n 1 (X := X) (kernelCycle G X) ≫ peel G n f = (-1 : ℤ)^n • f := by
  erw [extendAt_succ, extendAt_zero, peel, Preadditive.comp_zsmul,
    map_succ, ← assoc, ← CategoryTheory.Functor.map_comp, kernelCycle_projection,
    CategoryTheory.Functor.map_sub, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_comp, Preadditive.sub_comp, assoc, hf.2,
    comp_zero, sub_zero, id_comp]

/-- The normalized cochain is literally recovered, including its sign. -/
theorem recover_peel (f : T (n+2) X ⟶ Y) (hf : Normalized G (n+1) f) :
    liftMap G 1 (X := X) (kernelCycle G X) n ≫ peel G n f =
      reindex G X (Nat.one_add n) ≫ f := by
  rw [liftMap, Preadditive.zsmul_comp, assoc, kernelCycle_peel G f hf, mul_one,
    Preadditive.comp_zsmul, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
  rfl

end CatLib.Bar
