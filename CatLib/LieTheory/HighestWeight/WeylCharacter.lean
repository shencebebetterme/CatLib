/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.LieTheory.RootSystem.Weights
public import CatLib.LieTheory.HighestWeight.VermaModule
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.LinearAlgebra.Vandermonde

/-! # The two sides of Weyl's formulas -/

@[expose] public section

namespace CatLib.LieTheory

section Dominance

variable {ι K M N : Type*} [Field K] [CharZero K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  (Q : RootPairing ι K M N) (b : Q.Base)

/-- A weight `μ` is dominant integral if its pairing with each simple coroot
of the chosen base `b` is a nonnegative integer, as in (8.13). -/
def IsDominantIntegralWeight (μ : M) : Prop :=
  ∀ i ∈ b.support, ∃ n : ℕ, Q.coroot' i μ = n

/-- The Weyl vector for `b` is dominant integral: all of its simple-coroot
coordinates equal one. -/
theorem weylVector_isDominantIntegral [Fintype ι] [Q.IsCrystallographic] [Q.IsReduced] :
    IsDominantIntegralWeight Q b (weylVector Q b) := by
  intro i hi
  exact ⟨1, by simpa using coroot_weylVector Q b hi⟩

end Dominance

section

variable {P W : Type*} [AddCommGroup P] [Fintype W] [SMul W P]

/-- The Weyl alternant of `μ` has one signed monomial for each `w : W`,
with sign determined by the parity of its Coxeter length `length w`. -/
noncomputable def weylAlternant (length : W → ℕ) (μ : P) : AddMonoidAlgebra ℤ P :=
  ∑ w : W, AddMonoidAlgebra.single (w • μ) ((-1 : ℤ) ^ length w)

/-- For the positive roots `positive` and their half-sum `ρ`, this is
`e^ρ ∏ (1 - e^(-α))` in the integral group algebra of the weight lattice. -/
noncomputable def weylDenominator (positive : Finset P) (ρ : P) : AddMonoidAlgebra ℤ P :=
  AddMonoidAlgebra.single ρ 1 * ∏ α ∈ positive, (1 - AddMonoidAlgebra.single (-α) 1)

/-- The Weyl character identity in the integral group algebra, with the denominator
cleared. For the irreducible module `V` of dominant highest weight `μ`, Kirillov's
Theorem 8.34 asserts this equality, using `ev` to evaluate weights at Cartan elements. -/
def HasWeylCharacter {K H : Type*} [Field K] [LieRing H] [LieAlgebra K H]
    [LieRing.IsNilpotent H] (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule H V]
    [LieModule K H V] [FiniteDimensional K V] (ev : P →+ (H → K)) (hinj : Function.Injective ev)
    (length : W → ℕ) (positive : Finset P) (ρ μ : P) : Prop :=
  formalCharacter V ev hinj * weylDenominator positive ρ = weylAlternant length (μ + ρ)

/-- The product in Weyl's dimension formula, using the coroot evaluations
`pair μ α` at weights `μ` and positive roots `α`. -/
def weylDimensionProduct {ι : Type*} (positive : Finset ι) (pair : P → ι → ℚ)
    (ρ μ : P) : ℚ :=
  ∏ α ∈ positive, (pair (μ + ρ) α / pair ρ α)

end

/-- At the torus element `x`, the rank-one weights `n, n-2, …, -n` give a
geometric sum. Clearing the denominator also covers `x = x⁻¹`. -/
theorem slTwo_character_identity {R : Type*} [CommRing R] (n : ℕ) (x : Rˣ) :
    (∑ i ∈ Finset.range (n + 1), (x : R) ^ i * (↑x⁻¹ : R) ^ (n - i)) *
      ((x : R) - ↑x⁻¹) = (x : R) ^ (n + 1) - (↑x⁻¹ : R) ^ (n + 1) := by
  exact geom_sum₂_mul (x : R) (↑x⁻¹ : R) (n + 1)

/-- In type A the columns have descending powers. This order gives the factors
`x i - x j` for `i < j` in Kirillov's denominator identity. -/
theorem typeA_denominator {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ x i ^ j.rev.val).det =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  simpa [Matrix.projVandermonde, Matrix.rectVandermonde] using
    (Matrix.det_projVandermonde (fun _ : Fin n ↦ (1 : R)) x)

end CatLib.LieTheory
