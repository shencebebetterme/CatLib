/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Burau/Transposed.
-/
module

public import CatLib.BraidGroup.Words

@[expose] public section

open MulOpposite

namespace CatLib.ArtinBraid.GroupOn

variable {n : ℕ}

/-- Reversal of braids: the homomorphism to the opposite group that fixes every Artin
generator, so that a word goes to the word with its letters in the opposite order. -/
def reverse (n : ℕ) : GroupOn n →* (GroupOn n)ᵐᵒᵖ :=
  CatLib.ArtinBraid.GroupOn.lift (fun i => op (σ i))
    (fun i j h => by rw [← op_mul, ← op_mul, σ_comm h])
    (fun i j h => by rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← mul_assoc, ← mul_assoc,
      σ_braid h])

/-- Reversal fixes every generator. -/
@[simp]
theorem reverse_σ (i : Fin (n - 1)) : reverse n (σ i) = op (σ i) :=
  by simp [reverse]

/-- Reversal of braids is an involution. -/
theorem unop_reverse_unop_reverse (β : GroupOn n) :
    (reverse n (reverse n β).unop).unop = β := by
  induction β using CatLib.ArtinBraid.induction with
  | one => simp
  | gen i =>
    simp only [← show σ i = CatLib.ArtinBraid.generator _ i from rfl]
    simp
  | inv β h => rw [map_inv, unop_inv, map_inv, unop_inv, h]
  | mul β γ h₁ h₂ => rw [map_mul, unop_mul, map_mul, unop_mul, h₁, h₂]

/-- The reversed braid is trivial only for the trivial braid. -/
theorem unop_reverse_eq_one_iff {β : GroupOn n} : (reverse n β).unop = 1 ↔ β = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_one, unop_one]⟩
  rw [← unop_reverse_unop_reverse β, h, map_one, unop_one]

/-- Reverse every crossing without changing the order of the letters. -/
def mirror (n : ℕ) : GroupOn n ≃* GroupOn n where
  toFun x := (reverse n x).unop⁻¹
  invFun x := (reverse n x).unop⁻¹
  left_inv x := by simp [unop_reverse_unop_reverse]
  right_inv x := by simp [unop_reverse_unop_reverse]
  map_mul' x y := by simp

@[simp] theorem mirror_σ (i : Fin (n-1)) : mirror n (σ i) = (σ i)⁻¹ := by
  change (reverse n (σ i)).unop⁻¹ = _
  rw [reverse_σ, unop_op]

end CatLib.ArtinBraid.GroupOn
