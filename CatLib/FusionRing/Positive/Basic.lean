/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionRing.Positive.Examples
public import CatLib.RingTheory.ZPlusRing.Properties
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
/-! # Lemmas on `ℤ₊`-rings and based rings -/

section General

/-! ## Basic theory of `ℤ₊`-rings and based rings -/

open Module

namespace ZPlusRingB

variable {ι A : Type*} [Ring A] {b : Basis ι ℤ A}

/-- Two additive maps to `ℤ` that agree on the basis are equal. -/
theorem addMonoidHom_ext_int (b : Basis ι ℤ A) {f g : A →+ ℤ} (h : ∀ i, f (b i) = g (b i))
    (x : A) : f x = g x := by
  have : f.toIntLinearMap = g.toIntLinearMap := b.ext fun i => h i
  exact congrArg (fun F : A →ₗ[ℤ] ℤ => F x) this

section Based

variable {star : ι → ι}

end Based

end ZPlusRingB

end General
