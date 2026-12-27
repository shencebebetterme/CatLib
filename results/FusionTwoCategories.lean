/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 19:59:50 +08:00
-/
module

public import CatLib.CategoryTheory.Bicategory.HomModule.Reconstruction
public import CatLib.TwoCategory.Connected
public import CatLib.TwoCategory.Modules.Generator
public import CatLib.TwoCategory.Strictification
public import CatLib.TwoCategory.TwoVect
public import CatLib.TwoCategory.Condensation
public import CatLib.TwoCategory.Suspension.ModuleProduct
public import CatLib.TwoCategory.Gray.Braided.Residual

/-! # From bicategories to fusion 2-categories -/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## Strictification and semisimplicity -/

-- Replace a bicategory by a strict model and compare its hom categories.
#check strictification
#check strictification_strict

-- Finite semisimple linear categories admit matrix descriptions. Rank detects equivalence in 2Vect.
#check TwoVect.matrixEquivalence
#check TwoVect.equivalent_iff_rank_eq
#check TwoVect.decomposition

-- Separable monads split in Cat. Condensations compose.
#check SeparableMonad.splittingInCat
#check SeparableMonad.separable_iff_splits_in_cat
#check Condensation.comp

-- Present module categories and their functors by separable algebras and bimodules.
#check Bicategory.SeparableMonad.leftModPseudofunctor_isBiequivalence
#check Bicategory.SeparableMonad.delooping_module_equivalence
-- Relative products of right modules via the braided tensor product of separable algebras.
#check IsSeparableAlgebraObject.tensor
#check Bicategory.SeparableMonad.relativeProduct_obj
#check SemisimpleModuleCat.exists_relativeProduct

/-! ## Reconstruction from a generator -/

-- The regular module generates its module bicategory. A generator in a finite semisimple
-- 2-category gives a comparison with modules over its endomorphism category.
#check ModCat.regular_generates
#check exists_multifusion_generator
#check Comparison.locallyEquivalent
#check Comparison.reconstruction
#check Comparison.exists_reconstruction
#check CategoryTheory.Bicategory.exists_multifusion_equivalence_semisimpleModuleCat

-- In the connected case a simple object suffices.
#check simple_generates
#check Comparison.reconstructionAtSimple

/-! ## Loops at the unit -/

-- Interchange braids the loops. For connected fusion input the unit generates,
-- so comparison at the unit is a biequivalence of underlying bicategories.
#check Gray.MonoidStructure.braided
#check Gray.IsFusion.omega
#check Gray.IsFusion.unit_generates
#check Gray.IsFusion.reconstruction

-- Strong fusion can be detected on the rank or the equivalence class of the loop category.
#check Gray.IsFusion.stronglyFusion_iff_rank_one
#check Gray.IsFusion.stronglyFusion_iff_omega_vec


/-! ## Point particles and condensation -/

-- A maximal connected étale algebra in the loop category has a simple
-- splitting object. Its local modules are completely anisotropic.
#check SeparableSplitting.simple_of_connected
#check LocalModules.anisotropic_iff_maximal
#check Gray.IsFusion.exists_maximal_condensation
#check Gray.IsFusion.full_iff_unique_arrow

-- The supergroup and its parity classify the point-particle sector.
-- Condensation leaves Vec or sVec according to that parity.
#check Gray.BraidedFusion.pointParticles
#check Gray.BraidedFusion.fermions_iff_nontrivial_parity
#check Gray.BraidedFusion.hasEmergentFermions_iff
#check Gray.BraidedFusion.no_fermions_of_odd
#check Gray.BraidedFusion.no_fermions_iff_rank_one_condensation
#check Gray.BraidedFusion.residual_dichotomy
