/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 23:45:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BarTrace
import Mathlib.Tactic.Abel

/-! # The four low-degree faces and the ordinary comparison

Expand the general bar differential at the degrees used by the pentagon.
The comparison on tensor products of invariant vectors applies to the
ind-algebra because it needs only rotation of invariants.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild.Bar
open CategoryTheory MonoidalCategory MonObj Limits
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category* C] [MonoidalCategory C] (B : C) [MonObj B]
    {k : Type*} [Field k] [Abelian C] [MonoidalPreadditive C] [Linear k C]
    (p : Rotation k C)

local notation "Reg" => Bimod.regular (Mon.mk B)
local notation "U" => Bimod.forget (Mon.mk B) (B := Mon.mk B)

attribute [local instance] bimodPreadditive bimod_forget_additive

private theorem d₁ :
    (d B Reg 1).hom = μ[B] ▷ B - right B B := by
  change (U).map (d B Reg (0 + 1)) = _
  rw [d_succ, Functor.map_add, Functor.map_zsmul, d_zero, pow_one, neg_one_zsmul, ← sub_eq_add_neg]
  rfl

private theorem d₂ :
    (d B Reg 2).hom = μ[B] ▷ B ▷ B - right B B ▷ B + right B (B ⊗ B) := by
  change (U).map (d B Reg (1 + 1)) = _
  rw [d_succ, Functor.map_add, Functor.map_zsmul, show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_smul]
  have h := congrArg (tensorRight B).map (d₁ B)
  rw [Functor.map_sub] at h
  exact congrArg (fun f : ((B ⊗ B) ⊗ B) ⊗ B ⟶ (B ⊗ B) ⊗ B =>
    f + right B (B ⊗ B)) h

private theorem d₃ :
    (d B Reg 3).hom = μ[B] ▷ B ▷ B ▷ B - right B B ▷ B ▷ B +
      right B (B ⊗ B) ▷ B - right B ((B ⊗ B) ⊗ B) := by
  change (U).map (d B Reg (2 + 1)) = _
  rw [d_succ, Functor.map_add, Functor.map_zsmul, show (-1 : ℤ) ^ (2 + 1) = -1 by decide,
    neg_one_zsmul, ← sub_eq_add_neg]
  have h := congrArg (tensorRight B).map (d₂ B)
  rw [Functor.map_add, Functor.map_sub] at h
  exact congrArg (fun f : (((B ⊗ B) ⊗ B) ⊗ B) ⊗ B ⟶ ((B ⊗ B) ⊗ B) ⊗ B =>
    f - right B ((B ⊗ B) ⊗ B)) h

theorem boundary_one (x : 𝟙_ C ⟶ B ⊗ B) :
    boundary B p Reg 0 x = x ≫ μ[B] - p.rot B B x ≫ μ[B] := by
  rw [boundary_apply, d_zero, pow_one, neg_one_zsmul, ← sub_eq_add_neg]
  rfl

theorem boundary_two (x : 𝟙_ C ⟶ (B ⊗ B) ⊗ B) :
    boundary B p Reg 1 x = x ≫ μ[B] ▷ B - x ≫ right B B +
      p.rot (B ⊗ B) B x ≫ extend B μ[B] := by
  rw [boundary_apply, d₁, Preadditive.comp_sub, show (-1 : ℤ) ^ (1 + 1) = 1 by decide, one_smul]
  rfl

theorem boundary_three (x : ChainsThree B) :
    boundary B p Reg 2 x = x ≫ μ[B] ▷ B ▷ B - x ≫ right B B ▷ B + x ≫ right B (B ⊗ B) -
      p.rot ((B ⊗ B) ⊗ B) B x ≫ extend B (extend B μ[B]) := by
  rw [boundary_apply, d₂, Preadditive.comp_add, Preadditive.comp_sub,
    show (-1 : ℤ) ^ (2 + 1) = -1 by decide, neg_one_zsmul, ← sub_eq_add_neg]
  rfl

theorem boundary_four (x : ChainsFour B) :
    boundary B p Reg 3 x = x ≫ μ[B] ▷ B ▷ B ▷ B - x ≫ right B B ▷ B ▷ B +
      x ≫ right B (B ⊗ B) ▷ B - x ≫ right B ((B ⊗ B) ⊗ B) +
      p.rot (((B ⊗ B) ⊗ B) ⊗ B) B x ≫ extend B (extend B (extend B μ[B])) := by
  rw [boundary_apply, d₃, Preadditive.comp_sub, Preadditive.comp_add, Preadditive.comp_sub,
    show (-1 : ℤ) ^ (3 + 1) = 1 by decide, one_smul]
  rfl

variable [MonoidalLinear k C]

/-- The ordinary comparison preserves degree-three cycles. -/
theorem compare_three :
    (boundary B p Reg 2).comp (compareThree B k) =
      (compareTwo B k).comp (ordinaryThree B k) := by
  ext a b c d
  change boundary B p Reg 2 (compareThree B k (a ⊗ₜ[k] b ⊗ₜ[k] c ⊗ₜ[k] d)) =
    compareTwo B k (ordinaryThree B k (a ⊗ₜ[k] b ⊗ₜ[k] c ⊗ₜ[k] d))
  rw [boundary_three]
  simp [compareThree, compareTwo, ordinaryThree, invRight, invExtend, invCyclic,
    p.onPair, pair_left, right_pair, extend_pair, invMul]

/-- The ordinary comparison carries the five-term boundary to the
categorical pentagon boundary. -/
theorem compare_four :
    (boundary B p Reg 3).comp (compareFour B k) =
      (compareThree B k).comp (ordinaryFour B k) := by
  ext a b c d e
  change boundary B p Reg 3 (compareFour B k (a ⊗ₜ[k] b ⊗ₜ[k] c ⊗ₜ[k] d ⊗ₜ[k] e)) =
    compareThree B k (ordinaryFour B k (a ⊗ₜ[k] b ⊗ₜ[k] c ⊗ₜ[k] d ⊗ₜ[k] e))
  rw [boundary_four]
  simp [compareFour, compareThree, compareTwo, ordinaryFour, invRight, invExtend,
    invCyclic, p.onPair, pair_left, right_pair, extend_pair, invMul]

end CatLib.Frobenius.Hochschild.Bar
