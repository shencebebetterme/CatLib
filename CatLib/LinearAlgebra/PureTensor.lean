/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:31:03 +08:00
-/
module

/-
Parts of this file originally appeared in CatLib.Models.GradedVec.Twist.DoubleCentralizes.
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
-/

/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Nonvanishing of pure tensors over a field -/

@[expose] public section
open scoped TensorProduct
namespace CatLib

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- Over a field v ⊗ w is nonzero whenever both v and w are nonzero. -/
theorem tmul_ne_zero_of_ne_zero (k : Type*) [Field k] [Module k V] [Module k W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) : v ⊗ₜ[k] w ≠ 0 := by
  obtain ⟨φ,e⟩ := Module.Projective.exists_dual_eq_one k hw
  let T := (TensorProduct.rid k V).toLinearMap.comp (φ.lTensor V)
  intro h
  exact hv (by simpa [T,e] using congrArg T h)

/-- A pure tensor over a field vanishes exactly when one of its factors does. -/
theorem tmul_eq_zero_iff {k : Type*} [Field k] [Module k V] [Module k W] (x : V) (y : W) :
    x ⊗ₜ[k] y = 0 ↔ x = 0 ∨ y = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact tmul_ne_zero_of_ne_zero k (fun hx => hne (Or.inl hx)) (fun hy => hne (Or.inr hy)) h0
  · rintro (rfl | rfl)
    · exact TensorProduct.zero_tmul _ _
    · exact TensorProduct.tmul_zero _ _

end CatLib
