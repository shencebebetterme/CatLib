/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:22:53 +08:00
-/
import CatLib.Models.SlTwo.HandleBlocks
import CatLib.Models.SlTwo.CombAxis

/-! # Paired paths, quantum surface dimensions and generic rotations -/

open CatLib SlTwo CategoryTheory MonoidalCategory ModularFunctor

private theorem sum_weight_two (f : Weight 2 → ℕ) :
    ∑ a, f a = f 0 + f 1 + f 2 := Fin.sum_univ_three f

-- The Ising handle matrix restricts to !![3,1;1,3] on even weights.
private theorem ising_zero (g : ℕ) :
    handleMultiplicity 2 (g+1) 0 =
      3 * handleMultiplicity 2 g 0 + handleMultiplicity 2 g 2 := by
  have h := handleMultiplicity_succ 2 g 0
  simp only [sum_weight_two] at h
  norm_num [fusion,fusionCoeff,Nat.even_iff] at h
  omega

private theorem ising_two (g : ℕ) :
    handleMultiplicity 2 (g+1) 2 =
      handleMultiplicity 2 g 0 + 3 * handleMultiplicity 2 g 2 := by
  have h := handleMultiplicity_succ 2 g 2
  simp only [sum_weight_two] at h
  norm_num [fusion,fusionCoeff,Nat.even_iff] at h
  omega

example [Fintype (SimpleClass (SU2 2))] :
    Module.finrank ℂ (𝟙_ (SU2 2) ⟶ surfaceObject ℂ (C := SU2 2) 2 []) = 10 := by
  rw [SU2.finrank_closed_surface]
  norm_num [ising_zero,ising_two]

example [Fintype (SimpleClass (SU2 2))] :
    Module.finrank ℂ ((SU2.labels 2 2).rep ⟶ surfaceObject ℂ (C := SU2 2) 2 []) = 6 := by
  rw [SU2.finrank_surfaceObject]
  norm_num [ising_zero,ising_two]

-- In genus two the lattice has three independent coordinates.
example : Fintype.card (Comb.CombIndex 2) = 3 := Comb.card_combIndex (by decide)

example {γ : FreeGroup (Fin 2)} (hne : γ ≠ 1) :
    Transcendental (RotationField (Fin 2)) (Matrix.trace (genericRotations γ).1) :=
  transcendental_trace_genericRotations hne

#print axioms CatLib.SlTwo.petalMultiplicity_eq_card_colourPaths
#print axioms CatLib.SlTwo.SU2.finrank_surfaceObject
#print axioms CatLib.SlTwo.SU2.finrank_closed_surface
#print axioms CatLib.SlTwo.Comb.eventually_lattice_level
#print axioms CatLib.SlTwo.Comb.exists_cubes
#print axioms CatLib.exists_card_sub_le_finrank_span_image
#print axioms CatLib.SlTwo.Comb.rank_density_of_periodic_kernel
#print axioms CatLib.transcendental_trace_genericRotations
#print axioms CatLib.eq_zero_of_axisPairing_eq_zero
#print axioms CatLib.rotationAxis_detects
#print axioms CatLib.SlTwo.Comb.DetectsPeriodicKernel.of_rotationAxis
#print axioms CatLib.SlTwo.Comb.eventually_infinite_order
