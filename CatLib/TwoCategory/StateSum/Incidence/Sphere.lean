/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:36:30 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Incidence.Complex
public import CatLib.TwoCategory.StateSum.Incidence.Standard

/-! # The standard simplicial four-sphere

A face of the boundary of a simplex is a nonempty proper subset of
its vertices. The six signed 4-cells give exactly this complex and
satisfy the codimension-one pseudomanifold condition.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum

/-- The boundary of the abstract simplex on a finite vertex set. -/
def simplexBoundary (V : Type*) [Fintype V] [Nontrivial V] : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ s ≠ Finset.univ}
  isRelLowerSet_faces := by
    rintro s ⟨hs,h⟩
    exact ⟨hs,fun _ i e => ⟨e,fun a => h (Finset.univ_subset_iff.mp (a ▸ i))⟩⟩
  singleton_mem x := by
    refine ⟨Finset.singleton_nonempty x,fun h => ?_⟩
    obtain ⟨y,hy⟩ := exists_ne x
    exact hy (Finset.mem_singleton.mp (h.symm ▸ Finset.mem_univ y))

namespace Sphere
universe u

theorem support_eq :
    support sphere = (simplexBoundary (Fin 6)).toPreAbstractSimplicialComplex := by
  apply SetLike.ext
  intro s
  constructor
  · rintro ⟨hs,c,hc,e⟩
    obtain ⟨i,_,rfl⟩ := mem_cluster.mp hc
    refine ⟨hs,fun t => ?_⟩
    obtain ⟨j,hj⟩ := e i (t.symm ▸ Finset.mem_univ i)
    exact Fin.succAbove_ne i j hj
  · rintro ⟨hs,h⟩
    obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.eq_univ_iff_forall.mpr h)
    refine ⟨hs,_,facet_mem (Finset.mem_univ i),?_⟩
    intro x hx
    exact StateSum.contains (fun t => hi (t ▸ hx))

/-- The standard boundary with the orientation induced by the 5-simplex. -/
def triangulation :
    Triangulation (simplexBoundary (Fin 6)).toPreAbstractSimplicialComplex where
  cells := sphere
  generates := support_eq
  ordered := ordered_cells
  distinct := distinct
  once := boundary_nodup
  opposite _ := (show (boundary sphere true).Perm (boundary sphere false) from closed).mem_iff

/-- Every enumeration inducing this orientation of the abstract boundary
has value `|G|⁻¹`, for every choice of fourth cohomology class. -/
theorem triangulated_value {G k : Type u} [Group G] [Fintype G] [Field k] [CharZero k]
    (X : Triangulation (simplexBoundary (Fin 6)).toPreAbstractSimplicialComplex)
    (h : X.Compatible triangulation)
    (a : groupCohomology (trivialAssociatorCoefficients G kˣ) 4) :
    Presentation.ofClass G k a (Quot.mk _ X.presentation) = (Fintype.card G : k)⁻¹ := by
  rw [X.cohomology_eq triangulation h]
  exact ofClass a

end Sphere
end CatLib.TwoCategory.StateSum
