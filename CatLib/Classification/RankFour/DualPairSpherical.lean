/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:32:59 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairQuadraticWitness
public import CatLib.Classification.RankFour.DualPairContradiction

/-! # Sphericality of rank-four fusion categories with a dual pair -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib CatLib.SelfDualSphericalization
namespace CatLib.RankFour
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- A dual pair in the rank-four table forces a spherical structure. -/
theorem spherical_of_dualPair_numbering (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) : AdmitsSphericalStructure C := by
  by_contra none
  obtain ⟨Q⟩ := DualPairCover.quadratic_witness C x u dual none
  exact Q.impossible

/-- Theorem 4.1. Every rank-four complex fusion category containing a
non-self-dual simple admits a spherical structure. -/
theorem nonselfdual_spherical (rank : Fintype.card (SimpleClass C) = 4)
    (nonself : ∃ i : SimpleClass C, fusionDualClass ℂ i ≠ i) : AdmitsSphericalStructure C := by
  obtain ⟨e,u,d|d⟩ := category_number_duality ℂ rank
  · obtain ⟨i,hi⟩ := nonself
    obtain ⟨j,rfl⟩ := e.surjective i
    exact (hi (d j)).elim
  · exact spherical_of_dualPair_numbering e u d

/-- The same conclusion phrased in terms of isomorphisms of simple objects. -/
theorem spherical_of_not_selfDualSimples (rank : Fintype.card (SimpleClass C) = 4)
    (nonself : ¬SelfDualSimples C) : AdmitsSphericalStructure C := by
  apply nonselfdual_spherical rank
  by_contra! fixed
  apply nonself
  intro i
  let := simple_rightDual ℂ i.rep
  exact SimpleClass.of_eq_iff.mp ((SimpleClass.of_rep _).trans (fixed i).symm)

end CatLib.RankFour
