/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterClassification
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.DominantRestriction
public import CatLib.FusionCategory.EtaleComponents
public import CatLib.FusionCategory.MaximalCondensation
public import CatLib.FusionCategory.Witt.Anisotropic
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.FusionCategory.Witt.Condensation
public import CatLib.FusionCategory.Witt.DeligneProduct
public import CatLib.Models.FiniteGroupRepresentations.CosetCondensation
public import CatLib.TensorCategory.Equivariantization.SubgroupCondensation

/-! # The Witt group of non-degenerate braided fusion categories

Alexei Davydov, Michael Müger, Dmitri Nikshych and Victor Ostrik (2010). [Source](https://arxiv.org/pdf/1009.2117v2)

The paper works over an algebraically closed field of characteristic zero.
Étale extensions and transparent algebras lead to the reduction to a
completely anisotropic representative. The [chain guide](../../docs/CondensationChains.md)
separates these arguments from further consequences in CatLib.

[Paper 20 · scope and proofs](../../docs/papers/Morita.md#p20)
-/

open CatLib

-- Remark 3.2(ii). An étale algebra splits into connected factors.
-- CatLib also identifies their number and the matching of any two splittings.
#check IsEtaleAlgebraObject.connected_components
#check connected_decomposition_unique

-- Section 3.6, Proposition 3.16. Given A → B with A connected étale
-- and B commutative, test separability in the local category over A.
-- The equivalence on connected algebras remembers the map from A.
#check LocalModules.fromExtension_separable_iff
#check LocalModules.etaleExtensionEquivalence

-- Proposition 3.22. For a surjective braided tensor functor F with
-- right adjoint R, the induced algebra R(𝟙) is transparent.
-- The centrality argument itself works without dominance.
#check TensorFunctor.induced_transparent
#check TensorFunctor.induced_condensable
#check IsDominant.localModuleEquivalence

-- Remark 3.23. The largest Tannakian subcategory of the Müger center
-- contains all transparent étale algebras. For a connected étale algebra
-- in Rep(G), H is determined up to conjugacy. Free modules over functions
-- on G/H recover restriction to H.
#check ClosedSimpleClasses.exists_greatest_transparent_tannakian
#check FiniteGroupRepresentations.Spectrum.exists_cosetAlgebra
#check FiniteGroupRepresentations.cosetClass_eq_iff
#check FiniteGroupRepresentations.cosetModuleEquivalence
#check FiniteGroupRepresentations.freeCosetCondensation
#check FiniteGroupRepresentations.freeCosetCondensation_monoidal

-- Corollary 3.24. First compute with a given equivariantization.
-- For an arbitrary dominant linear braided tensor functor, construct
-- the group and action from the source, then identify the subgroup
-- and both braided equivalences, with the monoidal comparison.
#check EquivariantObject.cosetModuleEquivalence
#check EquivariantObject.freeCosetCondensation
#check EquivariantObject.freeCosetCondensation_monoidal
#check Deequivariantization.etale_quotient
#check IsDominant.restriction_of_isSum
#check IsDominant.exists_equivariant_restriction

/-! For the uniform choice of group and action, comparison arrows and
the index of a weakly terminal quotient, see the further results in
[Condensation in stages](../../results/CondensationChains.lean). -/

-- Proposition 4.8. Lagrangian algebras in Z(C) classify nonzero
-- indecomposable semisimple C-module categories.
#check FusionCenter.isMugerNondegenerate_center
#check FusionCenter.globalFPDim_center
#check ActionEnd.isFullCenter_algebra
#check ActionEnd.isFullCenter_iff
#check ActionEnd.IsFullCenter.lagrangian
#check SemisimpleModuleModel.fullCenter_iso_iff
#check SemisimpleModuleModel.exists_fullCenter
#check SemisimpleModuleModel.fullCenterEquiv

-- The class of any braided Deligne product is the sum of the two classes.
#check Witt.Product.ofDeligne
#check Witt.Product.add

-- The first step in the proof of Theorem 5.13 identifies maximality
-- with complete anisotropy of the local modules. This step also works
-- for a degenerate braiding.
#check LocalModules.anisotropic_iff_maximal

-- Theorem 5.13. A Witt class has a completely anisotropic representative,
-- unique up to linear braided equivalence.
#check Witt.condensation
#check Witt.exists_anisotropic_reduction
#check Witt.exists_unique_anisotropic
#check Witt.class_eq_iff_stablyEquivalent
