/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 14:20:20 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.BimodulePowers.Free


/-! # Endomorphisms of the free bimodule

The factor on the left acts by right multiplication, hence the opposite
algebra occurs on the left when endomorphisms multiply by composition.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimodulePowers
open CategoryTheory Category Limits MonoidalCategory
open scoped TensorProduct CatLib.BimoduleCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k R : Type u} [CommRing k] [Ring R] [Algebra k R]
local notation "𝓜" => Modules k R
local notation "𝒱" => ground k
local notation "A" => object k R

variable (k R)

/-- The two inner actions on the regular outer bimodule. -/
def inner : (Rᵐᵒᵖ ⊗[k] R) ≃ₗ[k] End (free k R) :=
  let e : (free k R ⟶ free k R) ≃ₗ[k] End (free k R) :=
    { toFun := End.of
      invFun := End.asHom
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  (TensorProduct.congr (MulOpposite.opLinearEquiv k).symm (LinearEquiv.refl k R)).trans
    ((freeHom (free k R)).symm.trans e)

variable {k R}

theorem inner_tmul (a : Rᵐᵒᵖ) (b p q : R) :
    underlying (inner k R (a ⊗ₜ[k] b)).asHom (p ⊗ₜ[k] q) =
      (p * a.unop) ⊗ₜ[k] (b * q) := rfl

theorem inner_value (a : Rᵐᵒᵖ) (b : R) :
    underlying (inner k R (a ⊗ₜ[k] b)).asHom (generator k R) = a.unop ⊗ₜ[k] b := by
  rw [generator, inner_tmul, one_mul, mul_one]

variable (k R)

/-- The algebra of bimodule endomorphisms of R ⊗ R. -/
def freeEnd : (Rᵐᵒᵖ ⊗[k] R) ≃ₐ[k] End (free k R) := by
  refine AlgEquiv.ofLinearEquiv (inner k R) ?_ ?_
  · apply End.ext
    apply free_ext
    rw [Algebra.TensorProduct.one_def, inner_value]
    rfl
  · intro x y
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [add_mul, map_add, map_add, add_mul, hx, hy]
    | tmul a b =>
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
      | tmul c d =>
        apply End.ext
        apply free_ext
        rw [Algebra.TensorProduct.tmul_mul_tmul, inner_value, End.mul_asHom,
          underlying_comp, inner_value, inner_tmul]
        rfl

variable {k R}

theorem freeEnd_tmul (a b p q : R) :
    underlying (freeEnd k R (MulOpposite.op a ⊗ₜ[k] b)).asHom (p ⊗ₜ[k] q) =
      (p * a) ⊗ₜ[k] (b * q) := inner_tmul _ _ _ _

end CatLib.BimodulePowers
