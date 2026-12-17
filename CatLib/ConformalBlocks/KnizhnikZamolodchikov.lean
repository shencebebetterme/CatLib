/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.Analytic.Basic

/-! # The three-point KZ equation in the real chamber (BK §1.4) -/

@[expose] public section
namespace CatLib.ConformalBlocks

open Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- On the real interval `0 < t < 1`, a KZ solution `f` at nonzero level parameter
`κ` differentiates to the sum of the two simple-pole terms. For a tensor product of
three representations, `Ω₁₂` and `Ω₂₃` are the split Casimirs on neighboring factors. -/
def IsThreePointKZSolution (κ : ℂˣ) (Ω₁₂ Ω₂₃ : V →ₗ[ℂ] V) (f : ℝ → V) : Prop :=
  ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f
    (((κ : ℂ) * (t : ℂ))⁻¹ • Ω₁₂ (f t) + ((κ : ℂ) * ((t : ℂ) - 1))⁻¹ • Ω₂₃ (f t)) t

/-- The asymptotic condition (1.4.5) on `f` with leading vector `v` and eigenvalue `eigenvalue`
of `Ω₁₂`. Along the positive real ray the chosen power is `t^(eigenvalue/κ)`. The analytic
remainder `r` vanishes at the origin. -/
def HasKZAsymptotic (κ : ℂˣ) (eigenvalue : ℂ) (v : V) (f : ℝ → V) : Prop :=
  ∃ r : ℝ → V, AnalyticAt ℝ r 0 ∧ r 0 = 0 ∧
    ∃ ε > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) ε, f t = ((t : ℂ) ^ (eigenvalue / (κ : ℂ))) • (v + r t)

end CatLib.ConformalBlocks
