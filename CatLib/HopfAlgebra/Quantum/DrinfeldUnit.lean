/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:18:11 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RAntipode

/-! # The Drinfeld element as a twist unit

The Yang–Baxter identity makes the flipped universal R-matrix a normalized
twist from the coproduct to its opposite. Its antipode unit is the
Drinfeld element. This construction does not require finite dimensionality.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuasitriangularStructure
open TensorLeg TensorProduct HopfAlgebra QuasiBialgebra TwistedBy
set_option backward.isDefEq.respectTransparency false
variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
local notation "Δ" => Bialgebra.comulAlgHom k H
local notation "σ" => Algebra.TensorProduct.comm k H H
local notation "S" => antipode k (A := H)
variable (q : QuasitriangularStructure k H)
local notation "r" => q.R.val

/-- EGNO 8.3.2, the quantum Yang–Baxter equation for the universal tensor. -/
theorem yangBaxter : firstTwo r * outerTwo r * lastTwo r =
    lastTwo r * outerTwo r * firstTwo r := by
  have h := firstTwo_deltaFirst (Δ) r q.R_mul_delta r
  rw [q.delta_first, map_mul, swapFirst_outerTwo, swapFirst_lastTwo, ← mul_assoc] at h
  exact h

private theorem counitFirst_flip (t : H ⊗[k] H) : counitFirst ((σ) t) = counitLast t := by
  induction t with
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem counitLast_flip (t : H ⊗[k] H) : counitLast ((σ) t) = counitFirst t := by
  induction t with
  | tmul a b => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

private theorem flipped_cocycle_legs : deltaFirst (Δ) ((σ) r) * firstTwo ((σ) r) =
    deltaLast (Δ) ((σ) r) * lastTwo ((σ) r) := by
  rw [← rotateLeft_deltaLast, ← rotateRight_deltaFirst, q.delta_last, q.delta_first]
  have h := congrArg (fun t => swapFirst (swapLast (swapFirst t))) q.yangBaxter
  simp only [map_mul, swapFirst_firstTwo, swapFirst_lastTwo, swapFirst_outerTwo,
    swapLast_firstTwo, swapLast_outerTwo, swapLast_lastTwo] at h ⊢
  simpa only [mul_assoc] using h

/-- Flipping R gives the normalized twist with coproduct Δᶜᵒᵖ. -/
theorem flipped_isTwist : IsBialgebraTwist k (flipUnit q.R) where
  counit_left := (counitFirst_flip r).trans q.counitLast_R
  counit_right := (counitLast_flip r).trans q.counitFirst_R
  cocycle := by
    refine q.flipped_cocycle_legs.symm.trans ?_
    rw [← assoc_pair_one]
    exact (map_mul (Algebra.TensorProduct.assoc k k k H H H) _ _).symm

/-- Drinfeld's invertible element u = ∑ S(bᵢ)aᵢ, where R = ∑ aᵢ ⊗ bᵢ. -/
def drinfeldUnit : Hˣ := antipodeUnit q.flipped_isTwist

theorem drinfeldUnit_val : q.drinfeldUnit.val = leftAction 1 ((σ) r) := rfl

/-- Formula (iii) of 8.9.5, u⁻¹ = ∑ bᵢ S²(aᵢ). -/
theorem drinfeldUnit_inv_val : (q.drinfeldUnit⁻¹).val =
    contract LinearMap.id ((S) ∘ₗ (S)) ((σ) r) := by
  change rightAction 1 ((σ) (q.R⁻¹).val) = _
  rw [← q.antipode_first_R]
  generalize r = t
  induction t with
  | tmul a b => simp [rightAction, contract]
  | add x y hx hy => simp only [map_add, hx, hy]

end CatLib.QuasitriangularStructure
