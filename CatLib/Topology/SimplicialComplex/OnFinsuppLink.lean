/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Links and stars in standard realisations, by index sets; the abstract complex of a link.
-/
public import CatLib.Topology.SimplicialComplex.OnFinsuppMap
public import CatLib.Topology.SimplicialComplex.SingularManifold
public import CatLib.Topology.PiecewiseLinear.CombinatorialManifold.Basic

@[expose] public section
/-! # Links and stars in standard realisations -/

namespace Geometry.SimplicialComplex

section general

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The faces of the link of `s` in a geometric complex are those of the link of `s` in its
abstract complex. -/
theorem toPreAbstractSimplicialComplex_link_eq (K : SimplicialComplex ℝ E) (s : Finset E) :
    (K.link s).toPreAbstractSimplicialComplex = K.toPreAbstractSimplicialComplex.link s := by
  ext t
  constructor
  · rintro ⟨ht, hd, hu⟩
    exact ⟨K.nonempty_of_mem_faces ht, hd.symm, Finset.union_comm s t ▸ hu⟩
  · rintro ⟨hne, hd, hu⟩
    exact ⟨K.down_closed hu Finset.subset_union_left hne, hd.symm, Finset.union_comm t s ▸ hu⟩

end general

end Geometry.SimplicialComplex
