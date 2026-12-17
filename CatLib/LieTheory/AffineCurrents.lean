/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Algebra.Lie.Loop
public import Mathlib.Algebra.Lie.Extension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Affine current modes and conformal weights -/

@[expose] public section

namespace CatLib.LieTheory

open scoped TensorProduct

/-- For Laurent-polynomial loops, the central cocycle of §7.1 attached to a symmetric
invariant form `B` on `𝔤`. Mathlib uses Res(f dg); the text uses Res(g df), so its
cocycle is the negative of Mathlib's. Completion to Laurent series is a further step. -/
noncomputable def affinePolynomialCocycle (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    (B : LinearMap.BilinForm ℂ 𝔤) (hinv : B.lieInvariant 𝔤) (hsymm : B.IsSymm) :=
  LieAlgebra.LoopAlgebra.twoCocycleOfBilinear ℂ ℤ 𝔤 (-B)
    (fun x y z ↦ by simp [hinv x y z]) hsymm.neg

/-- Adjoining a central complex line to the polynomial loop algebra of `𝔤` using the
book's residue cocycle and the symmetric invariant form `B`. -/
abbrev AffinePolynomialAlgebra (𝔤 : Type*) [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    (B : LinearMap.BilinForm ℂ 𝔤) (hinv : B.lieInvariant 𝔤) (hsymm : B.IsSymm) :=
  LieAlgebra.ofTwoCocycle (affinePolynomialCocycle 𝔤 B hinv hsymm)

/-- The central coefficient for modes `x[m]` and `y[n]` is zero unless the degrees
sum to zero; for opposite modes it is `m B(x,y)` as in (7.1.1). -/
theorem affineMode_residue {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    (B : LinearMap.BilinForm ℂ 𝔤) (m n : ℤ) (x y : 𝔤) :
    LieAlgebra.LoopAlgebra.residuePairing ℂ ℤ 𝔤 (-B)
        (AddMonoidAlgebra.single m 1 ⊗ₜ[ℂ] x) (AddMonoidAlgebra.single n 1 ⊗ₜ[ℂ] y) =
      if m + n = 0 then m • B x y else 0 := by
  simp only [LieAlgebra.LoopAlgebra.residuePairing_apply_apply,
    LieAlgebra.LoopAlgebra.toFinsupp_single_tmul]
  by_cases h : m = -n
  · subst m
    simp
  · have hsum : m + n ≠ 0 := fun hz ↦ h (eq_neg_of_add_eq_zero_left hz)
    simp [hsum, Finsupp.single_apply, h]

/-- At level `k`, Sugawara gives the scalar `k dim(𝔤)/(k+h∨)` for the Virasoro center.
Here `dimLie` and `dualCoxeter` record the two numerical invariants of the simple algebra.
The construction of the operators requires `k + dualCoxeter ≠ 0`. -/
def sugawaraCharge (k : ℚ) (dimLie dualCoxeter : ℕ) : ℚ :=
  k * dimLie / (k + dualCoxeter)

/-- With Casimir eigenvalue `casimir` and shifted level `κ = k + h∨`, the top conformal
weight is Δ = Casimir/(2κ). The Sugawara construction uses nonzero `κ`. -/
noncomputable def conformalWeight (casimir κ : ℂ) : ℂ := casimir / (2 * κ)

/-- In a homogeneous component of degree `d`, L₀ acts by `Δ - d`. A full positive turn
on blocks has the same exponential on every integer degree, including the top degree. -/
theorem twist_independent_of_degree (Δ : ℂ) (d : ℤ) :
    Complex.exp ((Δ - (d : ℂ)) * (2 * Real.pi * Complex.I)) =
      Complex.exp (Δ * (2 * Real.pi * Complex.I)) := by
  rw [sub_mul, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]

end CatLib.LieTheory
