/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 21:35:16 +08:00
-/
module

public import CatLib.Models.Fibonacci.Modular
public import CatLib.Models.FiniteGroupRepresentations.Fusion
public import CatLib.Models.FiniteVectorSpaces.Fusion
public import CatLib.Models.GradedVec.ParityTwist
public import CatLib.Models.GradedVec.Fusion
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.Models.Ising.Modular

/-!
# Worked examples of tensor categories

For graded vector spaces, `GradedVec.Categories` gives the ordinary tensor product
and fusion theorem. `GradedVec.Twist` constructs the category with associator `ω`.
For Ising and Fibonacci, each example's `Category` module gives the tensor products
of its simples. The `Ising` and `Fibonacci` modules then compute the ribbon traces
and prove modularity.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace books.Etingof_Tensor_Categories.Examples

open CatLib

universe u
variable (k G : Type u) [Field k] [Group G]

open scoped FiniteVectorSpaces FiniteGroupRepresentations

/-- Finite-dimensional vector spaces over a field form a fusion category with one
simple isomorphism class, represented by the ground field. -/
abbrev vec : SymmetricFusionCategory k (FGModuleCat.{u} k) := inferInstance

/-- EGNO Example 4.2.4. Convolution is biexact for finite-dimensional spaces
with degrees in any monoid, giving a ring category. -/
theorem gradedRing (M : Type u) [Monoid M] : RingCategory k (GradedVec k M) :=
  GradedVec.ringCategory k M

/-- For a finite group, finite-dimensional graded spaces form a fusion category.
Its simple objects are the one-dimensional spaces concentrated in one degree. -/
abbrev gradedVec [Finite G] : PointedFusionCategory k (GradedVec k G) := inferInstance

/-- A multiplicative three-cocycle twists the associator. The resulting category
is fusion for any finite grading group, in every characteristic. -/
abbrev twistedVec [Finite G] (ω : G → G → G → kˣ) (hω : IsAssociatorCocycle ω) :
    PointedFusionCategory k (TwistedGradedVec ω hω) := inferInstance

/-- A concrete three-cocycle on the cyclic group of order two. The associator
acts by `-1` on three odd degrees and by `1` on all other triples. -/
abbrev parityCocycle := GradedVec.paritySign ℚ

theorem parityCocycle_isCocycle : IsAssociatorCocycle parityCocycle :=
  GradedVec.paritySign_isCocycle ℚ

/-- The parity-graded rational fusion category with the sign associator. -/
abbrev parityTwist : PointedFusionCategory ℚ (TwistedGradedVec parityCocycle parityCocycle_isCocycle) := inferInstance

/-- Finite-dimensional representations of a finite group form a fusion category
when the group order is nonzero in the ground field (Maschke's hypothesis). -/
abbrev rep [Finite G] [NeZero (Nat.card G : k)] : SymmetricFusionCategory k (FDRep k G) := inferInstance

/-- The representation category of the symmetric group on three letters over ℚ. -/
abbrev repSymmetricThree : SymmetricFusionCategory ℚ (FDRep ℚ (Equiv.Perm (Fin 3))) := inferInstance

/-- The Ising category has three simples `𝟙, ψ, σ`, with `σ ⊗ σ ≅ 𝟙 ⊞ ψ`.
Here the spin twist is `exp(πi/8)`. -/
abbrev isingFusion : ModularFusionCategory ℂ Ising.Category := inferInstance

/-- The Ising ribbon trace gives an S-matrix with square `4I`. -/
theorem isingModular : Ising.ribbon.IsModular ℂ := Ising.modular

#check Ising.fermionTensorFermion
#check Ising.fermionTensorSpin
#check Ising.spinTensorSpin
#check Ising.sMatrix_eq

/-- The Fibonacci category has two simples `𝟙, τ`, with `τ ⊗ τ ≅ 𝟙 ⊞ τ`. -/
abbrev fibonacciFusion : ModularFusionCategory ℂ Fibonacci.Category := inferInstance

/-- The Fibonacci ribbon trace gives the S-matrix with rows `(1, φ)` and
`(φ, -1)`, where `φ` is the positive golden ratio. -/
theorem fibonacciModular : Fibonacci.ribbon.IsModular ℂ := Fibonacci.modular

#check Fibonacci.tauTensorTau
#check Fibonacci.sMatrix_eq

end books.Etingof_Tensor_Categories.Examples
