/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Modular.Data.ComplexCharacter
public import CatLib.Modular.Data.Premodular
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-! # Normalized modular data with Galois symmetry -/

namespace ModularData

open Finset

/-- Pre-modular data over the complex numbers with an invertible `S`-matrix, with the further
properties of the data of a modular category that the classification in low rank uses.  Here `D`
is a square root of the global dimension and `γ` a cube root of the quotient of the Gauss sum by
`D`; the matrices `S / D` and `diagonal (θ / γ)` then generate a representation of the modular
group. -/
structure IsCongruenceData {I : Type*} [Fintype I] [DecidableEq I] (N : I → I → I → ℕ)
    (dual : I → I) (one : I) (S : Matrix I I ℂ) (d θ : I → ℂ) (D γ : ℂ) : Prop where
  /-- The data are pre-modular data. -/
  pre : IsPremodularData N dual one S d θ
  /-- The `S`-matrix is invertible. -/
  det : IsUnit S.det
  /-- `D` is a square root of the global dimension. -/
  sq : D ^ 2 = ∑ x, d x ^ 2
  /-- `γ` is a cube root of the quotient of the Gauss sum by `D`. -/
  cube : γ ^ 3 * D = ∑ x, d x ^ 2 * θ x
  /-- The twists are roots of unity. -/
  twist : ∀ x, ∃ m : ℕ, 0 < m ∧ θ x ^ m = 1
  /-- There is a Frobenius–Perron dimension: a multiplicative function with real values at
  least one. -/
  fp : ∃ f : I → ℝ, (∀ x, 1 ≤ f x) ∧ ∀ x y, f x * f y = ∑ z, (N x y z : ℝ) * f z
  /-- Galois symmetry: a field automorphism `σ` permutes the rows of `S / D` up to signs, and
  its square permutes the entries of `θ / γ` in the same way. -/
  galois : ∀ σ : ℂ ≃+* ℂ, ∃ (π : Equiv.Perm I) (ε : I → ℂ), (∀ x, ε x = 1 ∨ ε x = -1) ∧
    (∀ x y, σ (S x y / D) = ε x * (S (π x) y / D)) ∧ ∀ x, σ (σ (θ x / γ)) = θ (π x) / γ

end ModularData
