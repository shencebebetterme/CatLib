/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:53:05 +08:00
-/
import CatLib.Analysis.SphericalLaplacian
import Mathlib.Analysis.Complex.Polynomial.Basic
import CatLib.LieTheory.LieGroups
import CatLib.LieTheory.ScalarExtension
import CatLib.LieTheory.SolvableSeries
import CatLib.LieTheory.SpecialLinear
import CatLib.LieTheory.CompleteReducibility
import CatLib.LieTheory.RootSystem.Classical
import CatLib.RepresentationTheory.Chevalley

/-! Standalone clients for Kirillov's Lie group, representation and structure theorems. -/

open CatLib CatLib.LieTheory CatLib.RepresentationTheory
open scoped TensorProduct

-- The sign character is allowed on disconnected compact groups.
example {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] (χ : G →* ℝˣ)
    (hc : Continuous (fun g ↦ (χ g : ℝ))) (g : G) : |(χ g : ℝ)| = 1 :=
  abs_character_eq_one_of_compact χ hc g

-- The rotation need not preserve orientation.
example (u : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    Laplacian.laplacian (f ∘ u) x = Laplacian.laplacian f (u x) :=
  laplacian_comp_linearIsometryEquiv u f x

-- The book's complexification has the scalar as its first tensor factor.
example {L N : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing N] [LieAlgebra ℝ N]
    [LieAlgebra ℂ N] [IsScalarTower ℝ ℂ N] (ρ : L →ₗ⁅ℝ⁆ N) (x : L) :
    liftLieBaseChange (A := ℂ) ρ (Complex.I ⊗ₜ[ℝ] x) = Complex.I • ρ x := rfl

-- Test the one-coordinate edge case of the matrix-unit argument.
example : Representation.IsIrreducible
    (Representation.ofDistribMulAction ℂ (Matrix.SpecialLinearGroup (Fin 1) ℂ) (Fin 1 → ℂ)) :=
  specialLinearGroup_standard_irreducible

-- Weyl applies to the actual traceless matrix algebra.
example (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V] :
    ComplementedLattice (LieSubmodule ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) V) := by
  have := specialLinear_semisimple (K := ℂ) (n := Fin 2)
  exact weyl_complete_reducibility ℂ _ V

-- The solvable case does not require a hypothesis on the ambient algebra's dimension.
example (L V : Type*) [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [LieRingModule L V] [LieModule ℂ L V]
    [LieAlgebra.IsSolvable L] [LieModule.IsIrreducible ℂ L V] : Module.finrank ℂ V = 1 :=
  finrank_eq_one_of_isSolvable_of_isIrreducible ℂ L V

example (L : Type*) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] :
    LieAlgebra.HasTrivialRadical ℂ (L ⧸ LieAlgebra.radical ℂ L) := quotient_radical_hasTrivialRadical

example (x : Fin 4 → ℤ) :
    Module.preReflection (Pi.single 2 1 + Pi.single 3 1)
      ((LinearMap.proj 2 : (Fin 4 → ℤ) →ₗ[ℤ] ℤ) + LinearMap.proj 3) x =
      Function.update (Function.update x 2 (-x 3)) 3 (-x 2) :=
  reflection_sum_coordinates 2 3 (by decide) x
