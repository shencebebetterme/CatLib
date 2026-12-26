/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.Topology.SimplicialComplex.Flip
public import CatLib.Topology.SimplicialComplex.SingularManifold.Laws

@[expose] public section
/-! # Renaming the vertices by a map that is injective on them -/

namespace PreAbstractSimplicialComplex

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {K L : PreAbstractSimplicialComplex V}

omit [DecidableEq V] in
/-- The points of a face are vertices. -/
theorem subset_vertices_of_mem {t : Finset V} (ht : t ∈ K.faces) : (t : Set V) ⊆ K.vertices :=
  fun _ hx => mem_of_subset ht (Finset.singleton_subset_iff.2 hx) (Finset.singleton_nonempty _)

omit [DecidableEq V] in
/-- For a map that is injective on a set `A`, finite subsets of `A` are contained in each other
as soon as their images are. -/
theorem subset_of_image_subset_image {f : V → W} {A : Set V} (hf : Set.InjOn f A)
    {t u : Finset V} (ht : (t : Set V) ⊆ A) (hu : (u : Set V) ⊆ A)
    (h : t.image f ⊆ u.image f) : t ⊆ u := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := Finset.mem_image.1 (h (Finset.mem_image_of_mem f hx))
  rwa [← hf (hu hy) (ht hx) hxy]

omit [DecidableEq V] in
/-- Under a renaming that is injective on the vertices, a set of vertices is a face exactly when
its image is a face of the image. -/
theorem image_mem_faces_map_of_injOn {f : V → W} (hf : Set.InjOn f K.vertices) {t : Finset V}
    (ht : (t : Set V) ⊆ K.vertices) : t.image f ∈ (K.map f).faces ↔ t ∈ K.faces := by
  rw [mem_faces_map]
  constructor
  · rintro ⟨t', ht', h⟩
    have h1 := subset_of_image_subset_image hf (subset_vertices_of_mem ht') ht h.subset
    have h2 := subset_of_image_subset_image hf ht (subset_vertices_of_mem ht') h.symm.subset
    rwa [← Finset.Subset.antisymm h1 h2]
  · exact fun h => ⟨t, h, rfl⟩

end PreAbstractSimplicialComplex
