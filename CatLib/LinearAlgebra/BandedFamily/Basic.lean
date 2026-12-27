/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Analysis.Complex.Basic

/-! # Finite-range lattice operators with rational coefficients
-/

@[expose] public section
noncomputable section
namespace CatLib
open MvPolynomial Finset

/-- The coefficients of a banded operator on `(ι → ℤ) × κ`: a finite set of shifts, a numerator
for each shift and pair of indices, and a common denominator, all polynomials in `A` and in one
variable for each coordinate. -/
structure BandedFamily (ι κ : Type*) where
  /-- The shifts. -/
  shifts : Finset (ι → ℤ)
  /-- The numerators, from the index of the source to that of the target. -/
  num : (ι → ℤ) → κ → κ → MvPolynomial (Option ι) ℂ
  /-- The common denominator. -/
  den : MvPolynomial (Option ι) ℂ

namespace BandedFamily

variable {ι κ : Type*}

/-- The values of the variables at the parameter `A` and the point `σ`. -/
def point {K : Type*} [DivisionRing K] (A : K) (σ : ι → ℤ) : Option ι → K :=
  fun v => v.elim A fun i => A ^ σ i

variable (T : BandedFamily ι κ)

/-- The coefficient of the shift `s` at the parameter `A` and the point `σ`. -/
def coeff {K : Type*} [Field K] [Algebra ℂ K] (A : K) (σ s : ι → ℤ) (l l' : κ) : K :=
  aeval (point A σ) (T.num s l l') / aeval (point A σ) T.den

/-- The operator `f` sends the vectors of the point `σ` where the banded operator does. Where the
denominator vanishes nothing is asked. -/
def ActsAt [Fintype κ] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (e : (ι → ℤ) → κ → W) (f : W →ₗ[ℂ] W) (A : ℂ) (σ : ι → ℤ) : Prop :=
  aeval (point A σ) T.den ≠ 0 →
    ∀ l, f (e σ l) = ∑ s ∈ T.shifts, ∑ l' : κ, T.coeff A σ s l l' • e (σ + s) l'

/-- The cube of side `L` above the point `σ₀`. -/
def cube [Fintype ι] [DecidableEq ι] (σ₀ : ι → ℤ) (L : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Finset.Ico (σ₀ i) (σ₀ i + L)

/-- The points that the shifts reach from the cube of side `L` above `σ₀`. -/
def cubeTargets [Fintype ι] [DecidableEq ι] (σ₀ : ι → ℤ) (L : ℕ) : Finset (ι → ℤ) :=
  Finset.image₂ (· + ·) (cube σ₀ L) T.shifts

/-- The matrix of the banded operator on the cube of side `L` above `σ₀`, the parameter being the
variable of the field of rational functions. A column lists the image of a vector of the cube. -/
def block [Fintype ι] [DecidableEq ι] (σ₀ : ι → ℤ) (L : ℕ) :
    Matrix (T.cubeTargets σ₀ L × κ) (cube σ₀ L × κ) (RatFunc ℂ) := fun y x =>
  if ((y.1 : ι → ℤ) - (x.1 : ι → ℤ)) ∈ T.shifts then
    T.coeff (RatFunc.X : RatFunc ℂ) (x.1 : ι → ℤ) ((y.1 : ι → ℤ) - (x.1 : ι → ℤ)) x.2 y.2
  else 0

end BandedFamily

end CatLib
