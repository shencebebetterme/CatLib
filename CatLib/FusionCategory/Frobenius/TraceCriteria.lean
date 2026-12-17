/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:10:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.HighAdjoint
public import CatLib.FusionCategory.Frobenius.Converse

/-! # Two trace criteria and the bounded-powers criterion

Burciu, Palcoux and Shen, Propositions 4.2 and 8.3. The first equivalence
is pointwise in a ribbon category and requires no modularity. The second
uses the sum of squares attached to the chosen pivot. For a spherical pivot
this is the global dimension.
-/

public section
namespace CatLib.Frobenius
open CategoryTheory FusionCenter ColoredBraid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The high-content character and conjugation-character tests both detect
unit eigenvalues on every simple-color block. -/
theorem Palcoux.proposition42 [BraidedCategory C] (r : RibbonStructure C) :
    (SimpleSpectrum C ↔ HighPureCharacters (SimpleClass.rep (C := C))) ∧
    (SimpleSpectrum C ↔ HighAdjoint (SimpleClass.rep (C := C))) :=
  ⟨simple_iff.trans high_pure_iff.symm, (adjoint_iff r).symm⟩

attribute [local instance 2000] Ring.toIntAlgebra

/-- Each integrality or boundedness condition of Proposition 8.3 is
equivalent to divisibility on simple objects. -/
theorem Palcoux.proposition83 (p : PivotalStructure C) :
    (SphericalDivisibility p ↔ ∀ V : C, IsIntegral ℤ (diagonal ℂ p V (sumSquares p))) ∧
    (SphericalDivisibility p ↔ ∀ V : C, BoundedDiagonal p V (sumSquares p)) ∧
    (SphericalDivisibility p ↔ CentralBounds p) := by
  have b : (∀ V : C, BoundedDiagonal p V (sumSquares p)) → SphericalDivisibility p :=
    fun h => (centralBounds_iff p).mp (fun Z _ => h Z.1)
  refine ⟨⟨diagonal_isIntegral p, fun h => b fun V => ?_⟩,
    ⟨boundedDiagonal_of_sphericalDivisibility p, b⟩, (centralBounds_iff p).symm⟩
  let K : IntermediateField ℚ ℂ := ⊥
  let : FiniteDimensional ℚ K :=
    FiniteDimensional.of_injective (IntermediateField.botEquiv ℚ ℂ).toLinearMap
      (IntermediateField.botEquiv ℚ ℂ).injective
  let : NumberField K := {}
  exact ⟨K, inferInstance, boundedCoordinates_of_isIntegral K (h V)⟩

/-- The last assertion of Proposition 8.3. Any object containing all
simples suffices, whether or not it has been equipped with a central lift. -/
theorem Palcoux.proposition83_generator (p : PivotalStructure C) (V : C)
    (gen : ∀ X : C, Simple X → Nonempty (Retract X V)) :
    SphericalDivisibility p ↔ BoundedDiagonal p V (sumSquares p) := by
  refine ⟨fun h => boundedDiagonal_of_sphericalDivisibility p h V, ?_⟩
  intro bound X sx
  obtain ⟨a⟩ := gen X sx
  exact isIntegral_of_bounded_diagonal p a.i a.r a.retract _ bound

end CatLib.Frobenius
