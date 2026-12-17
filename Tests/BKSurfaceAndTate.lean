/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 16:44:57 +08:00
-/
import CatLib.ModularFunctor.HandleBlocks
import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint
import CatLib.CategoryTheory.Semisimple.SupportedFunctor
import CatLib.LinearAlgebra.TateLattices
import CatLib.ConformalBlocks.Coinvariants
import CatLib.Modular.GroupPresentation

/-! # Clients of the surface, semisimplicity and coinvariant constructions -/

open CatLib CategoryTheory MonoidalCategory

-- A block with a dual insertion recovers every specified outgoing morphism.
example {C : Type*} [Category* C] [MonoidalCategory C] (W Y : C) [HasLeftDual W] (f : W ⟶ Y) :
    ModularFunctor.blockWithDualAtInfinity W Y
      ((ModularFunctor.blockWithDualAtInfinity W Y).symm f) = f :=
  Equiv.apply_symm_apply _ _

-- The identity is continuous in the intrinsic lattice topology, so every basic
-- lattice maps into any other up to a finite-dimensional supplement.
example {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [TopologicalSpace K] [DiscreteTopology K] (L : TateLattices K V ι) (i j : ι) :
    AlmostContained (L.lattice i) (L.lattice j) := by
  simpa using L.image_almostContained L (LinearMap.id : V →ₗ[K] V) (@continuous_id _ L.topology) i j

#print axioms ModularGroupPresentation.existsUnique_hom
#print axioms Semisimple.exact_of_semisimple
#print axioms Semisimple.corepresentable_of_finiteSupport
#print axioms Semisimple.corepresentedNatEquiv
#print axioms ModularFunctor.blockWithDualAtInfinity
#print axioms ModularFunctor.handleSummand
#print axioms ModularFunctor.handleCoevaluation
#print axioms ModularFunctor.handleVacuum
#print axioms ModularFunctor.handleVacuum_π_unit
#print axioms ModularFunctor.handleVacuum_π_ne
#print axioms ModularFunctor.handlebodyState
#print axioms TateLattices.submodulesBasis
#print axioms TateLattices.topology
#print axioms TateLattices.hasBasis_zero
#print axioms TateLattices.topologicalAddGroup
#print axioms TateLattices.continuous_functional_iff
#print axioms TateLattices.continuous_linearMap_iff
#print axioms TateLattices.image_almostContained
#print axioms ConformalBlocks.coefficientSubmodule
#print axioms ConformalBlocks.coinvariants_modIdeal
#print axioms ConformalBlocks.coinvariants_modIdeal_mk
