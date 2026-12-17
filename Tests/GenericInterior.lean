/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:37:36 +08:00
-/
import CatLib.AlgebraicGeometry.GenericInterior

/-! # Principal neighborhoods of the generic point in an affine image -/

open CatLib.Affine PrimeSpectrum Topology
variable {k A B : Type*} [CommRing A] [CommRing B]

/-- The closure of a constructible set containing a minimal prime already
forces that prime to be interior to the original set. -/
example {s : Set (PrimeSpectrum A)} (hs : IsConstructible s) {p : PrimeSpectrum A}
    (hp : p.asIdeal ∈ minimalPrimes A) (h : p ∈ closure s) : p ∈ interior s := by
  obtain ⟨q, hq, hle⟩ := (mem_closure_constructible_iff hs p).mp h
  obtain rfl := le_antisymm hle ((isMin_iff.mpr hp) hle)
  exact mem_interior_of_minimalPrime hs hp hq

/-- Exhibit a basic open `D(a)` in the image with `f(a) ≠ 0`. -/
example [Field k] [Algebra k A] [Algebra k B] [Algebra.FiniteType k A]
    [Algebra.FiniteType k B] [IsDomain B] (f : A →ₐ[k] B)
    (h : RingHom.ker f ∈ minimalPrimes A) :
    ∃ a : A, f a ≠ 0 ∧ (basicOpen a : Set (PrimeSpectrum A)) ⊆ Set.range (comap f.toRingHom) := by
  obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (ker_mem_interior_range_comap f h) isOpen_interior
  exact ⟨a, ha, hsub.trans interior_subset⟩

#print axioms mem_closure_constructible_iff
#print axioms mem_interior_constructible_iff
#print axioms mem_interior_of_minimalPrime
#print axioms mem_interior_range_comap_of_finitePresentation
#print axioms ker_mem_interior_range_comap
