/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:20:09 +08:00
-/
module

public import CatLib.Classification.RankFour.ConductorBounds

/-! # Sphericality of every complex fusion category of rank four

The dimension dichotomy of Dong–Palcoux–Plessis, *Grothendieck rings of
complex fusion categories: rank 4*, Theorem 3.1 (v2). The conductor bounds
come from the canonical action of the Drinfeld center of the spherical
cover. In the exceptional branch the three nonunit Perron dimensions
identify the Fibonacci product directly.
-/

@[expose] public section
namespace CatLib.RankFour
open CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Some conjugate of the intrinsic dimension is the global Perron
dimension, unless the ring is the Fibonacci square with intrinsic dimension
five. We obtain sphericality in both branches. -/
theorem dimension_dichotomy_of_rank_four (rank : Nat.card (SimpleClass C) = 4)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    AdmitsSphericalStructure C ∧
      ((∃ σ : ℂ ≃ₐ[ℚ] ℂ, σ (categoricalDimOfIso ℂ s) = (fusionGlobalFPDim (C := C) ℂ : ℂ)) ∨
      (categoricalDimOfIso ℂ s = 5 ∧ Model.fibonacciSquared.Represents C ∧
        fusionGlobalFPDim (C := C) ℂ = (15 + 5 * Real.sqrt 5) / 2)) := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  rw [Nat.card_eq_fintype_card] at rank
  exact dimension_dichotomy_of_conductors rank (conductorBounds rank) s

/-- A rank-four complex fusion category has a pseudo-unitary Galois
conjugate, with the only possible exception identified by dimension and ring. -/
theorem galois_dichotomy_of_rank_four (rank : Nat.card (SimpleClass C) = 4)
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    (∃ σ : ℂ ≃ₐ[ℚ] ℂ, letI := FusionCategory.conjugate (C := C) σ.toRingEquiv; IsPseudoUnitary C) ∨
      (categoricalDimOfIso ℂ s = 5 ∧ Model.fibonacciSquared.Represents C ∧
        fusionGlobalFPDim (C := C) ℂ = (15 + 5 * Real.sqrt 5) / 2) := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass C)
  rw [Nat.card_eq_fintype_card] at rank
  exact (galois_dichotomy_of_conductors rank (conductorBounds rank) s).2

/-- Every complex fusion category of rank four admits a spherical structure. -/
theorem spherical_of_rank_four (rank : Nat.card (SimpleClass C) = 4) :
    AdmitsSphericalStructure C :=
  (dimension_dichotomy_of_rank_four rank (FusionCenter.simpleDoubleDualIso ℂ)).1

end CatLib.RankFour
