/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:37:06 +08:00
-/
import CatLib.TwoCategory.StateSum.Incidence.Sphere
import Mathlib.GroupTheory.Perm.Finite

/-! Closed ordered simplicial complexes and the standard 4-sphere. -/

open CatLib CatLib.TwoCategory StateSum

namespace TriangulationTests

theorem faces (s : Finset (Fin 6)) :
    s ∈ support sphere ↔ 1 ≤ s.card ∧ s.card ≤ 5 := by
  rw [Sphere.support_eq]
  change s.Nonempty ∧ s ≠ Finset.univ ↔ _
  have h := Finset.card_le_univ s
  rw [← Finset.card_pos,Ne,← Finset.card_eq_iff_eq_univ]
  simp only [Fintype.card_fin] at h ⊢
  omega

/-- Any compatible list on the given complex must have six facets. -/
theorem length (X : Triangulation (simplexBoundary (Fin 6)).toPreAbstractSimplicialComplex)
    (e : X.Compatible Sphere.triangulation) : X.cells.length = 6 :=
  (X.perm Sphere.triangulation e).length_eq.trans Sphere.sphere_length

/-- The same computation works on every oriented enumeration. -/
theorem six (X : Triangulation (simplexBoundary (Fin 6)).toPreAbstractSimplicialComplex)
    (e : X.Compatible Sphere.triangulation)
    (a : groupCohomology (trivialAssociatorCoefficients (Equiv.Perm (Fin 3)) ℚˣ) 4) :
    Presentation.ofClass (Equiv.Perm (Fin 3)) ℚ a (Quot.mk _ X.presentation) = 1 / 6 := by
  rw [Sphere.triangulated_value X e,Fintype.card_perm,Fintype.card_fin]
  norm_num [Nat.factorial]

end TriangulationTests

#print axioms TriangulationTests.faces
#print axioms TriangulationTests.length
#print axioms TriangulationTests.six
#print axioms StateSum.edge_iff_face
#print axioms StateSum.top_iff
#print axioms Triangulation.closed
#print axioms Triangulation.unique_sewing
#print axioms Triangulation.top
#print axioms Triangulation.perm
#print axioms Triangulation.class_eq
#print axioms Triangulation.value_eq
#print axioms Triangulation.cohomology_eq
#print axioms Sphere.ordered_cells
#print axioms Sphere.ordered_tetra
#print axioms Sphere.distinct
#print axioms Sphere.no_repeat
#print axioms Sphere.boundary_nodup
#print axioms Sphere.boundary_length
#print axioms Sphere.support_eq
#print axioms Sphere.triangulation
#print axioms Sphere.triangulated_value
