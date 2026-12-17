/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:18:19 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Incidence.LinkCancellation
public import CatLib.TwoCategory.StateSum.Incidence.Sphere

/-! # Link counts on the standard simplicial four-sphere

The link of an `n`-face of a simplex boundary consists of the nonempty
proper subsets of the remaining vertices. Counting them directly verifies
the hypotheses for cancellation in Douglas–Reutter, Lemma 4.1.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Sphere
open Incidence
open scoped Classical

/-- Below top dimension in the complementary simplex every subset of
the prescribed size is a face of the link. -/
theorem boundary_linkCount {V : Type*} [Fintype V] [Nontrivial V] {n : ℕ}
    (s : Face (simplexBoundary V).toPreAbstractSimplicialComplex n) (d : ℕ)
    (h : n + 1 + (d + 1) < Fintype.card V) :
    linkCount (simplexBoundary V).toPreAbstractSimplicialComplex s d =
      (Fintype.card V - (n + 1)).choose (d + 1) := by
  unfold linkCount linkFaces
  rw [Finset.filter_true_of_mem, Finset.card_powersetCard, Finset.card_sdiff_of_subset
    (Finset.subset_univ _), Finset.card_univ, s.property.2]
  intro t ht
  obtain ⟨i,card⟩ := Finset.mem_powersetCard.mp ht
  have dis := (Finset.subset_sdiff.mp i).2.symm
  refine ⟨?_,fun eq => h.ne ?_⟩
  · apply Finset.card_pos.mp
    rw [Finset.card_union_of_disjoint dis, s.property.2]
    omega
  · rw [← s.property.2, ← card, ← Finset.card_union_of_disjoint dis, eq, Finset.card_univ]

/-- An edge has link counts `(4,6,4)`, a triangle has `(3,3)`, and a
tetrahedron has two incident top cells. -/
theorem linkEuler : LinkEuler (simplexBoundary (Fin 6)).toPreAbstractSimplicialComplex where
  edge e := by
    rw [boundary_linkCount e 0 (by decide), boundary_linkCount e 2 (by decide),
      boundary_linkCount e 1 (by decide)]
    decide
  triangle f := by
    rw [boundary_linkCount f 0 (by decide), boundary_linkCount f 1 (by decide)]
    decide
  tetra t := by
    rw [boundary_linkCount t 0 (by decide)]
    decide

end CatLib.TwoCategory.StateSum.Sphere
