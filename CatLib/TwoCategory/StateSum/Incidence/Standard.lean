/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:34:44 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Examples

/-! # Ordered incidences of the standard four-sphere

The six oriented facets of the ordered 5-simplex have distinct vertex
tuples. Each of their fifteen common tetrahedra occurs once positively
and once negatively. We count in the explicit increasing list of facets
and transport the conclusions along its permutation to the chain.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Sphere

private def enumeration : Chain (Fin 6) :=
  ([0,1,2,3,4,5] : List (Fin 6)).map (facet id true)

private theorem enumeration_perm : enumeration.Perm sphere := by
  apply List.Perm.map
  apply List.perm_of_nodup_nodup_toFinset_eq (by decide) (Finset.nodup_toList _)
  rw [Finset.toList_toFinset]
  decide

/-- Every facet inherits the strict order of the six vertices. -/
theorem ordered_cells : ∀ c ∈ sphere, StrictMono c.v := by
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_cluster.mp hc
  exact Fin.strictMono_succAbove i

/-- Every tetrahedron in a facet is strictly ordered. -/
theorem ordered_tetra (c : Cell (Fin 6)) (hc : c ∈ sphere) (i : Fin 5) :
    StrictMono (tetra c i) :=
  (ordered_cells c hc).comp (Fin.strictMono_succAbove i)

/-- The standard sphere has six facets. -/
theorem sphere_length : sphere.length = 6 :=
  enumeration_perm.length_eq.symm.trans (by decide)

/-- No two facets have the same vertex tuple, even ignoring signs. -/
theorem distinct : (sphere.map Cell.v).Nodup :=
  (enumeration_perm.map Cell.v).nodup_iff.mp (by decide)

private theorem positive_perm :
    (boundary enumeration true).Perm (boundary sphere true) :=
  enumeration_perm.flatMap_right (fun c => faces c true)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
/-- The positive boundary contains no repeated tetrahedron. -/
theorem no_repeat : (boundary sphere true).Nodup :=
  positive_perm.nodup_iff.mp (by decide)

/-- Neither sign contains any repeated tetrahedron. -/
theorem boundary_nodup (b : Bool) : (boundary sphere b).Nodup := by
  cases b
  · exact (show (boundary sphere true).Perm (boundary sphere false) from closed).nodup_iff.mp
      no_repeat
  · exact no_repeat

/-- There are fifteen tetrahedral slots of each orientation. -/
theorem boundary_length (b : Bool) : (boundary sphere b).length = 15 := by
  have p : (boundary sphere true).length = 15 :=
    positive_perm.length_eq.symm.trans (by decide)
  cases b
  · exact (show (boundary sphere true).Perm (boundary sphere false) from closed).length_eq.symm.trans p
  · exact p

end CatLib.TwoCategory.StateSum.Sphere
